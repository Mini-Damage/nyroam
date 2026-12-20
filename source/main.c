/*
 * New York Roam - Nintendo DS port (libnds / devkitARM)
 *
 * Same city layout as the browser version: Manhattan with its real street
 * numbers, Brooklyn, Queens, the Bronx, Jersey City, Central Park, LaGuardia,
 * bridges, and the Empire State-style tower.
 *
 * Top screen    : 3D view (DS hardware GPU, textured buildings)
 * Bottom screen : map with your position. Drag the stylus to look around.
 *
 * Controls
 *   D-pad       walk (up/down forward/back, left/right strafe)
 *   L / R       turn left / right  (Y / A also turn)
 *   X / B       look up / down
 *   Touch drag  look around
 *   Hold START  run
 */
#include <nds.h>
#include <string.h>

/* ---------- world constants (identical to the HTML version) ---------- */
enum { AW = 16, SW = 7, CX = 64, CZ = 20, OX = 14, NX = 50, SK = 50, NM = 254, NZ = SK + NM + 10 };
enum { LW = 14, LD = 8, LG = 15, LX = 17 };
#define W (NX * CX)
#define D (NZ * CZ)

/* 1 DS unit = 32 m.  Both v16 vertices and f32 translations are units*4096,
   so metres -> fixed point is simply metres*128. */
#define M(x) ((x) * 128)

#define MAXCELLS 56   /* quad budget: DS draws ~2000 polys / 6144 verts per frame */

/* ---------- utility ---------- */
static int clampi(int v, int a, int b) { return v < a ? a : v > b ? b : v; }
static int fdiv(int a, int b) { int q = a / b; if ((a % b) && ((a < 0) != (b < 0))) q--; return q; }
static int rdiv(int n, int d) { return fdiv(2 * n + d, 2 * d); }
static int gj(int km) { return NZ - 1 - (SK + km); }

static u32 hs(u32 a, u32 b, u32 c) {
    u32 h = a * 374761393u + b * 668265263u + c * 2246822519u + 0x9E3779B1u;
    h = (h ^ (h >> 13)) * 1274126177u;
    return h ^ (h >> 16);
}
static int rn(u32 a, u32 b, u32 c, int m) { return (int)(hs(a, b, c) % (u32)m); }

/* ---------- terrain (ported from tyOf in the HTML) ---------- */
static const short KP[13][3] = {
    {0,5,8},{6,4,9},{16,3,9},{30,2,10},{46,0,11},{60,0,12},{100,0,12},
    {140,0,11},{150,1,11},{175,2,10},{200,3,9},{225,4,8},{253,5,8}
};
static short lo[NM], hi[NM];
static u8 TY[NX * NZ];   /* 0 water, 1 city, 2 park, 3 airport */

static int tyOf(int i, int j) {
    int km = NZ - 1 - j - SK, kc = clampi(km, 0, NM - 1), a = i - OX;
    if (a >= 0 && a < 13 && km >= 0 && km < NM && a >= lo[kc] && a <= hi[kc])
        return (a >= 4 && a <= 6 && km >= 91 && km <= 142) ? 2 : 1;
    if (i >= OX + 6 && i <= OX + 7 && km >= -14 && km <= -11) return 2;
    {
        int m = OX + lo[kc] - 6; if (m > 9) m = 9;
        if (i <= m && km >= -20 && km <= 235) return i >= (km > 150 ? 5 : 0) ? 1 : 0;
    }
    if (i >= OX + hi[kc] + 4) {
        if (i >= 36 && i <= 41 && km >= 96 && km <= 118) return 3;
        if (i >= 34 && i <= 35 && km >= -26 && km <= -18) return 2;
        return 1;
    }
    return 0;
}
static int land(int i, int j) { return i >= 0 && j >= 0 && i < NX && j < NZ && TY[i * NZ + j] > 0; }
static int isPark(int i, int j) { return i >= 0 && j >= 0 && i < NX && j < NZ && TY[i * NZ + j] >= 2; }

/* bridges: walkable decks over water, in metres */
static int BR[8][3], nBR = 0;   /* xa, xb, z */
static int gz(int km) { return gj(km) * CZ + CZ / 2; }

static void initWorld(void) {
    for (int k = 0; k < NM; k++)
        for (int q = 1; q < 13; q++)
            if (k <= KP[q][0]) {
                int d = KP[q][0] - KP[q - 1][0];
                lo[k] = KP[q - 1][1] + rdiv((KP[q][1] - KP[q - 1][1]) * (k - KP[q - 1][0]), d);
                hi[k] = KP[q - 1][2] + rdiv((KP[q][2] - KP[q - 1][2]) * (k - KP[q - 1][0]), d);
                break;
            }
    for (int i = 0; i < NX; i++)
        for (int j = 0; j < NZ; j++) TY[i * NZ + j] = (u8)tyOf(i, j);
    static const int ebk[4] = {20, 12, 32, 91};
    for (int n = 0; n < 4; n++) {
        int km = ebk[n];
        BR[nBR][0] = (OX + hi[km] + 1) * CX; BR[nBR][1] = (OX + hi[km] + 4) * CX; BR[nBR][2] = gz(km); nBR++;
    }
    BR[nBR][0] = 10 * CX; BR[nBR][1] = (OX + lo[210]) * CX; BR[nBR][2] = gz(210); nBR++;
}

/* ---------- player ---------- */
static int px, pz;                 /* metres * 256 */
static int yaw, pitch;             /* 15-bit angles: 32768 = 360 degrees */
#define ES_I (OX + 6)
#define ES_J (gj(66))

static int blocked(int xf, int zf) {
    int xm = xf >> 8, zm = zf >> 8;
    for (int q = 0; q < nBR; q++)
        if (xm >= BR[q][0] - 8 && xm <= BR[q][1] + 8 && abs(zm - BR[q][2]) < 6) return 0;
    int i = xm / CX, j = zm / CZ;
    if (xf < 0 || zf < 0 || !land(i, j)) return 1;
    if (isPark(i, j)) return 0;
    int lx = xf - i * CX * 256, lz = zf - j * CZ * 256;
    return lx > 2342 && lx < 14042 && lz > 1318 && lz < 3802;   /* 9.15..54.85, 5.15..14.85 m */
}

/* ---------- colours ---------- */
static u16 shade(u16 c, int k) {   /* k/16 */
    return RGB15(((c & 31) * k) >> 4, (((c >> 5) & 31) * k) >> 4, (((c >> 10) & 31) * k) >> 4);
}
static const u16 TINT[4][6] = {
    { RGB15(25,18,15), RGB15(22,15,12), RGB15(26,20,16), RGB15(21,13,11), RGB15(26,22,17), RGB15(23,17,13) },
    { RGB15(27,25,22), RGB15(28,26,21), RGB15(25,23,20), RGB15(23,21,18), RGB15(26,24,24), RGB15(25,22,19) },
    { RGB15(27,26,24), RGB15(23,22,21), RGB15(28,27,24), RGB15(21,21,20), RGB15(26,25,22), RGB15(25,24,22) },
    { RGB15(20,22,24), RGB15(18,21,23), RGB15(22,24,25), RGB15(16,18,20), RGB15(20,21,23), RGB15(19,21,23) }
};
static const short TH[4][2] = { {12,18}, {22,32}, {38,52}, {60,85} };
#define C_ROAD  RGB15(6, 6, 8)
#define C_WALK  RGB15(23, 22, 20)
#define C_GRASS RGB15(9, 15, 7)
#define C_TARMAC RGB15(14, 14, 15)
#define C_WATER RGB15(5, 11, 17)
#define C_DECK  RGB15(14, 14, 15)

/* ---------- lots ---------- */
typedef struct { int t, h, c1, c2, so; u16 tint; } Lot;
static void lotInfo(int i, int j, int n, Lot *L) {
    int km0 = NZ - 1 - j - SK, kc = clampi(km0, 0, NM - 1), tl;
    if (i >= OX && i < OX + 13) tl = kc < 100 ? 100 : kc < 160 ? 60 : 30;
    else if (i < OX && i >= OX + lo[kc] - 9 && kc < 100) tl = 90;
    else tl = 20;
    u32 id = (u32)(i * NZ + j), nn = (u32)n;
    int r = rn(id, nn, 1, 1000) * (30 + 70 * tl / 100) / 100;
    int t = r < 350 ? 0 : r < 650 ? 1 : r < 900 ? 2 : 3;
    L->t = t;
    L->h = TH[t][0] + (TH[t][1] - TH[t][0]) * rn(id, nn, 2, 1000) / 1000;
    L->tint = TINT[t][rn(id, nn, 3, 6)];
    L->so = rn(id, nn, 7, 32);
    L->c1 = L->c2 = 0;
    if (t >= 2) {
        L->c1 = 12 + rn(id, nn, 4, 8);
        if (t == 3 && rn(id, nn, 5, 100) < 65) L->c2 = 8 + rn(id, nn, 6, 8);
    }
}

/* ---------- facade texture (32x32, 4x4 windows) ---------- */
static u16 facade[32 * 32];
static int texId;
static void buildTexture(void) {
    for (int y = 0; y < 32; y++)
        for (int x = 0; x < 32; x++) {
            int cx = x >> 3, cy = y >> 3, lx = x & 7, ly = y & 7;
            u16 c = RGB15(30, 29, 27);
            if (ly == 7) c = RGB15(24, 23, 21);
            else if (lx >= 2 && lx <= 5 && ly >= 1 && ly <= 5) {
                if (rn(cx, cy, 99, 100) < 45) c = RGB15(31, 27, 13);       /* lit */
                else c = RGB15(5, 7, 11);                                  /* dark */
                if (lx == 3 && ly >= 1) c = (c == RGB15(5,7,11)) ? RGB15(9,11,15) : RGB15(24,19,8);
            }
            facade[y * 32 + x] = c;
        }
}

/* ---------- drawing primitives (all coords are v16 = metres*128) ---------- */
static void flat(int x0, int z0, int x1, int z1, int y, u16 c) {
    glColor(c); glBegin(GL_QUADS);
    glVertex3v16(x0, y, z0); glVertex3v16(x1, y, z0);
    glVertex3v16(x1, y, z1); glVertex3v16(x0, y, z1);
    glEnd();
}
/* textured wall facing +/-z */
static void wallZ(int x0, int x1, int y0, int y1, int z, u16 c, int s0, int sw, int th) {
    glColor(c); glBegin(GL_QUADS);
    glTexCoord2t16(s0 * 16, th * 16);        glVertex3v16(x0, y0, z);
    glTexCoord2t16((s0 + sw) * 16, th * 16); glVertex3v16(x1, y0, z);
    glTexCoord2t16((s0 + sw) * 16, 0);       glVertex3v16(x1, y1, z);
    glTexCoord2t16(s0 * 16, 0);              glVertex3v16(x0, y1, z);
    glEnd();
}
/* textured wall facing +/-x */
static void wallX(int z0, int z1, int y0, int y1, int x, u16 c, int s0, int sw, int th) {
    glColor(c); glBegin(GL_QUADS);
    glTexCoord2t16(s0 * 16, th * 16);        glVertex3v16(x, y0, z0);
    glTexCoord2t16((s0 + sw) * 16, th * 16); glVertex3v16(x, y0, z1);
    glTexCoord2t16((s0 + sw) * 16, 0);       glVertex3v16(x, y1, z1);
    glTexCoord2t16(s0 * 16, 0);              glVertex3v16(x, y1, z0);
    glEnd();
}
static void sides(int x0, int x1, int y0, int y1, int z0, int z1, u16 c, int so) {
    int th = (y1 - y0) / 64, swx = (x1 - x0) / 56, swz = (z1 - z0) / 56;
    if (swx < 1) swx = 1;
    if (swz < 1) swz = 1;
    wallZ(x0, x1, y0, y1, z0, c, so, swx, th);
    wallZ(x0, x1, y0, y1, z1, shade(c, 13), so, swx, th);
    wallX(z0, z1, y0, y1, x0, shade(c, 11), so, swz, th);
    wallX(z0, z1, y0, y1, x1, shade(c, 11), so, swz, th);
}

/* ---------- per-frame cell list ---------- */
typedef struct { int i, j, d2; Lot lot[3]; } Cell;
static Cell cells[MAXCELLS];
static int ncell;

static void relPos(int wx, int wz, int *rx, int *rz) {   /* world metres -> f32 relative to camera */
    *rx = ((wx << 8) - px) >> 1;
    *rz = ((wz << 8) - pz) >> 1;
}
#define EYE_F32 (-218)   /* 1.7 m */

static void gather(void) {
    int s = sinLerp((s16)yaw), c = cosLerp((s16)yaw);
    int cmx = px >> 8, cmz = pz >> 8, pi = cmx / CX, pj = cmz / CZ;
    ncell = 0;
    for (int j = pj - 8; j <= pj + 8; j++)
        for (int i = pi - 2; i <= pi + 2; i++) {
            if (!land(i, j)) continue;
            int dx = i * CX + CX / 2 - cmx, dz = j * CZ + CZ / 2 - cmz, d2 = dx * dx + dz * dz;
            int dot = (-dx * s - dz * c) >> 12;
            if (d2 > 70 * 70 && dot < -30) continue;
            if (ncell == MAXCELLS && d2 >= cells[ncell - 1].d2) continue;
            int k = ncell < MAXCELLS ? ncell++ : ncell - 1;
            while (k > 0 && cells[k - 1].d2 > d2) { cells[k] = cells[k - 1]; k--; }
            cells[k].i = i; cells[k].j = j; cells[k].d2 = d2;
            if (!isPark(i, j) && !(i == ES_I && j == ES_J))
                for (int n = 0; n < 3; n++) lotInfo(i, j, n, &cells[k].lot[n]);
            else for (int n = 0; n < 3; n++) cells[k].lot[n].h = 0;
        }
}

static void drawCells(int textured) {
    for (int k = 0; k < ncell; k++) {
        Cell *C = &cells[k];
        int rx, rz; relPos(C->i * CX, C->j * CZ, &rx, &rz);
        glPushMatrix();
        glTranslate3f32(rx, EYE_F32, rz);
        int ty = TY[C->i * NZ + C->j], hasLots = C->lot[0].h > 0;
        if (!textured) {
            flat(0, 0, M(CX), M(CZ), 0, ty == 3 ? C_TARMAC : C_ROAD);
            flat(M(8), M(3.5), M(56), M(16.5), 32, ty == 2 ? C_GRASS : ty == 3 ? C_TARMAC : C_WALK);
        }
        if (hasLots)
            for (int n = 0; n < 3; n++) {
                Lot *L = &C->lot[n];
                int x0 = M(LX - LW / 2 + n * LG), x1 = x0 + M(LW), z0 = M(CZ / 2 - LD / 2), z1 = M(CZ / 2 + LD / 2);
                int top = 32 + M(L->h);
                if (!textured) {
                    flat(x0, z0, x1, z1, top, shade(L->tint, 11));
                } else {
                    sides(x0, x1, 32, top, z0, z1, L->tint, L->so);
                }
                if (L->c1) {
                    int cx0 = x0 + M(2.5), cx1 = x1 - M(2.5), cz0 = M(CZ / 2) - M(2.4), cz1 = M(CZ / 2) + M(2.4);
                    int t2 = top + M(L->c1);
                    if (!textured) flat(cx0, cz0, cx1, cz1, t2, shade(L->tint, 12));
                    else sides(cx0, cx1, top, t2, cz0, cz1, L->tint, L->so);
                    if (L->c2) {
                        int sx0 = (x0 + x1) / 2 - M(2.75), sx1 = (x0 + x1) / 2 + M(2.75), t3 = t2 + M(L->c2);
                        if (!textured) flat(sx0, M(CZ / 2) - M(1.5), sx1, M(CZ / 2) + M(1.5), t3, shade(L->tint, 12));
                        else sides(sx0, sx1, t2, t3, M(CZ / 2) - M(1.5), M(CZ / 2) + M(1.5), L->tint, L->so);
                    }
                }
            }
        glPopMatrix(1);
    }
}

/* Empire State-style tower, one cell centre */
static void drawTower(int textured) {
    int rx, rz; relPos(ES_I * CX, ES_J * CZ, &rx, &rz);
    if (abs(rx) > 30000 || abs(rz) > 30000) return;
    glPushMatrix();
    glTranslate3f32(rx, EYE_F32, rz);
    u16 st = RGB15(27, 26, 23);
    int cx = M(32), cz = M(10);
    if (textured) {
        sides(cx - M(16), cx + M(16), 0, M(64), cz - M(9), cz + M(9), st, 3);
        sides(cx - M(10), cx + M(10), M(64), M(100), cz - M(6.5), cz + M(6.5), st, 9);
        sides(cx - M(4.5), cx + M(4.5), M(100), M(122), cz - M(4.5), cz + M(4.5), st, 17);
    } else {
        flat(cx - M(16), cz - M(9), cx + M(16), cz + M(9), M(64), shade(st, 11));
        flat(cx - M(10), cz - M(6.5), cx + M(10), cz + M(6.5), M(100), shade(st, 11));
        flat(cx - M(4.5), cz - M(4.5), cx + M(4.5), cz + M(4.5), M(122), shade(st, 12));
        /* lit spire, drawn as two crossed quads */
        glColor(RGB15(31, 29, 18)); glBegin(GL_QUADS);
        glVertex3v16(cx - 80, M(122), cz); glVertex3v16(cx + 80, M(122), cz);
        glVertex3v16(cx + 10, M(156), cz); glVertex3v16(cx - 10, M(156), cz);
        glVertex3v16(cx, M(122), cz - 80); glVertex3v16(cx, M(122), cz + 80);
        glVertex3v16(cx, M(156), cz + 10); glVertex3v16(cx, M(156), cz - 10);
        glEnd();
    }
    glPopMatrix(1);
}

/* bridge decks (128 m segments so they fit in v16) */
static void drawBridges(void) {
    for (int q = 0; q < nBR; q++) {
        for (int xa = BR[q][0]; xa < BR[q][1]; xa += 128) {
            int xb = xa + 128 < BR[q][1] ? xa + 128 : BR[q][1];
            int rx, rz; relPos(xa, BR[q][2], &rx, &rz);
            if (abs(rx) > 34000 || abs(rz) > 34000) { if (abs(rx + M(64)) > 34000) continue; }
            glPushMatrix();
            glTranslate3f32(rx, EYE_F32, rz);
            flat(0, -M(7), M(xb - xa), M(7), 40, C_DECK);
            glPopMatrix(1);
        }
    }
}

static void render(void) {
    gather();
    glMatrixMode(GL_MODELVIEW);
    glLoadIdentity();
    glRotateXi(-pitch);
    glRotateYi(-yaw);

    glPolyFmt(POLY_ALPHA(31) | POLY_CULL_NONE | POLY_ID(1));

    /* pass 1: flat colours (water, roads, sidewalks, roofs, bridges) */
    glBindTexture(0, 0);
    glPushMatrix();
    glTranslate3f32(0, EYE_F32 - 64, 0);
    flat(-30000, -30000, 30000, 30000, 0, C_WATER);
    glPopMatrix(1);
    drawCells(0);
    drawBridges();
    drawTower(0);

    /* pass 2: textured building walls */
    glBindTexture(0, texId);
    drawCells(1);
    drawTower(1);
}

/* ---------- bottom screen map ---------- */
static u16 mapBuf[256 * 192];
static u16 *mapGfx;
static void buildMap(void) {
    for (int y = 0; y < 192; y++)
        for (int x = 0; x < 256; x++) {
            int i = x * NX / 256, j = y * NZ / 192;
            u16 c = RGB15(5, 11, 17);
            if (land(i, j)) {
                int t = TY[i * NZ + j];
                c = t == 2 ? RGB15(9, 15, 7) : t == 3 ? RGB15(16, 16, 17)
                    : (i >= OX && i < OX + 13) ? RGB15(26, 25, 22) : RGB15(21, 20, 18);
            }
            mapBuf[y * 256 + x] = c;
        }
    for (int dy = -2; dy <= 2; dy++)   /* tower marker */
        for (int dx = -2; dx <= 2; dx++) {
            int x = (ES_I * CX + CX / 2) * 256 / W + dx, y = (ES_J * CZ) * 192 / D + dy;
            if (x >= 0 && x < 256 && y >= 0 && y < 192) mapBuf[y * 256 + x] = RGB15(31, 25, 4);
        }
}
static void drawMap(void) {
    memcpy(mapGfx, mapBuf, sizeof(mapBuf));
    int x = (px >> 8) * 256 / W, y = (pz >> 8) * 192 / D;
    for (int dy = -2; dy <= 2; dy++)
        for (int dx = -2; dx <= 2; dx++) {
            int xx = x + dx, yy = y + dy;
            if (xx >= 0 && xx < 256 && yy >= 0 && yy < 192) mapGfx[yy * 256 + xx] = RGB15(31, 6, 4);
        }
    int fx = x + ((-sinLerp((s16)yaw) * 6) >> 12), fy = y + ((-cosLerp((s16)yaw) * 6) >> 12);
    if (fx >= 0 && fx < 256 && fy >= 0 && fy < 192) mapGfx[fy * 256 + fx] = RGB15(31, 31, 31);
}

/* ---------- setup & main loop ---------- */
static void initVideo(void) {
    lcdMainOnTop();
    videoSetMode(MODE_0_3D);
    videoSetModeSub(MODE_5_2D);
    vramSetBankA(VRAM_A_TEXTURE);
    vramSetBankC(VRAM_C_SUB_BG);
    int bg = bgInitSub(3, BgType_Bmp16, BgSize_B16_256x256, 0, 0);
    mapGfx = (u16 *)bgGetGfxPtr(bg);

    glInit();
    glEnable(GL_TEXTURE_2D);
    glClearColor(23, 15, 13, 31);        /* dusk orange */
    glClearPolyID(63);
    glClearDepth(0x7FFF);
    glViewport(0, 0, 255, 191);

    glGenTextures(1, &texId);
    glBindTexture(0, texId);
    glTexImage2D(0, 0, GL_RGB, TEXTURE_SIZE_32, TEXTURE_SIZE_32, 0,
                 TEXGEN_TEXCOORD | GL_TEXTURE_WRAP_S | GL_TEXTURE_WRAP_T, facade);

    glMatrixMode(GL_PROJECTION);
    glLoadIdentity();
    gluPerspective(70, 256.0 / 192.0, 0.05, 7.5);
    glMatrixMode(GL_MODELVIEW);
}

int main(void) {
    initWorld();
    buildTexture();
    initVideo();
    buildMap();

    px = ((OX + 6) * CX) << 8;
    pz = ((ES_J + 1) * CZ) << 8;
    yaw = (-65 * 32768 / 360) & 0x7FFF;
    pitch = 0;

    int frame = 0, lastX = -1, lastY = -1;
    drawMap();

    while (1) {
        scanKeys();
        u32 h = keysHeld();

        /* look: stylus drag on the bottom screen */
        if (h & KEY_TOUCH) {
            touchPosition t; touchRead(&t);
            if (lastX >= 0) {
                yaw = (yaw - (t.px - lastX) * 45) & 0x7FFF;
                pitch = clampi(pitch - (t.py - lastY) * 35, -6000, 6000);
            }
            lastX = t.px; lastY = t.py;
        } else lastX = lastY = -1;

        /* look: buttons */
        if (h & (KEY_L | KEY_Y)) yaw = (yaw + 150) & 0x7FFF;
        if (h & (KEY_R | KEY_A)) yaw = (yaw - 150) & 0x7FFF;
        if (h & KEY_X) pitch = clampi(pitch + 100, -6000, 6000);
        if (h & KEY_B) pitch = clampi(pitch - 100, -6000, 6000);

        /* walk */
        int fx = ((h & KEY_UP) ? 1 : 0) - ((h & KEY_DOWN) ? 1 : 0);
        int sx = ((h & KEY_RIGHT) ? 1 : 0) - ((h & KEY_LEFT) ? 1 : 0);
        int moved = 0;
        if (fx || sx) {
            int sp = (h & KEY_START) ? 56 : 30;            /* 13 or 7 m/s at 60 fps, *256 */
            int s = sinLerp((s16)yaw), c = cosLerp((s16)yaw);
            int dx = ((-s * fx + c * sx) * sp) >> 12, dz = ((-c * fx - s * sx) * sp) >> 12;
            if (!blocked(px + dx, pz)) px += dx;
            if (!blocked(px, pz + dz)) pz += dz;
            px = clampi(px, 0, (W - 1) << 8);
            pz = clampi(pz, 0, (D - 1) << 8);
            moved = 1;
        }

        render();
        glFlush(GL_WBUFFERING);
        swiWaitForVBlank();

        if (moved || (h & (KEY_L | KEY_R | KEY_Y | KEY_A | KEY_TOUCH))) {
            if ((++frame & 3) == 0) drawMap();
        }
    }
    return 0;
}
