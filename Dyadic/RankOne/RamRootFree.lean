module

public import Dyadic.RankOne.RamCTZ
public import Dyadic.RankOne.RootFreeExecution

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne Dyadic.RamScan Dyadic.RamCTZ

/- Independent Boolean program. PCs 0..36 are the content scan and CTZ.
At 41 haltZ means accept, at 42 haltA means reject. No output buffer.
Control 0..2 = n,w,1, 3..4 = triangle indices, 5..6 = pivots,
7..10 = address / binary search scratch, 11 = total shift, 12 = flag,
13 = input shift, 14 = current precision, 15 = target shift.
Data registers in polar: 0..3 = Di(k,l),Dj(k,l), 4..6 = a,b,c,
7 = RHS. In diagonal: 3 = a, 7 = aggregate then odd pivot,
5..6 = square row entries. Products wrap at w, equality is tested
after clearing the high bits by a left/right shift pair. At precision
one only diagonal loads are used to reconstruct the square row. -/

def code : Array Instr := #[
  -- dispatch
  /- 37 -/ .cmpEQC 12 13 1,
  /- 38 -/ .jumpIfC 12 41,
  /- 39 -/ .subC 14 1 13,
  /- 40 -/ .jump 43,
  -- yes
  /- 41 -/ .haltZ,
  -- no
  /- 42 -/ .haltA,
  -- cross
  /- 43 -/ .constC 3 0,
  -- crossR
  /- 44 -/ .cmpEQC 12 3 0,
  /- 45 -/ .jumpIfC 12 241,
  /- 46 -/ .movC 4 3,
  -- crossC
  /- 47 -/ .cmpEQC 12 4 0,
  /- 48 -/ .jumpIfC 12 111,
  /- 49 -/ .cmpEQC 12 3 4,
  /- 50 -/ .jumpIfC 12 109,
  /- 51 -/ .movC 7 3,
  /- 52 -/ .movC 8 4,
  /- 53 -/ .cmpLTC 12 7 8,
  /- 54 -/ .jumpIfC 12 57,
  /- 55 -/ .movC 7 4,
  /- 56 -/ .movC 8 3,
  /- 57 -/ .addC 9 0 0,
  /- 58 -/ .subC 9 9 7,
  /- 59 -/ .addC 9 9 2,
  /- 60 -/ .mulC 9 9 7,
  /- 61 -/ .shrC 9 9 2,
  /- 62 -/ .subC 8 8 7,
  /- 63 -/ .addC 9 9 8,
  /- 64 -/ .loadD 5 9,
  /- 65 -/ .shrD 5 5 13,
  /- 66 -/ .constD 4 1,
  /- 67 -/ .andD 4 4 5,
  /- 68 -/ .constD 2 0,
  /- 69 -/ .eqD 12 4 2,
  /- 70 -/ .jumpIfC 12 109,
  /- 71 -/ .movC 5 3,
  /- 72 -/ .movC 6 4,
  /- 73 -/ .movC 7 5,
  /- 74 -/ .movC 8 5,
  /- 75 -/ .cmpLTC 12 7 8,
  /- 76 -/ .jumpIfC 12 79,
  /- 77 -/ .movC 7 5,
  /- 78 -/ .movC 8 5,
  /- 79 -/ .addC 9 0 0,
  /- 80 -/ .subC 9 9 7,
  /- 81 -/ .addC 9 9 2,
  /- 82 -/ .mulC 9 9 7,
  /- 83 -/ .shrC 9 9 2,
  /- 84 -/ .subC 8 8 7,
  /- 85 -/ .addC 9 9 8,
  /- 86 -/ .loadD 4 9,
  /- 87 -/ .shrD 4 4 13,
  /- 88 -/ .movC 7 6,
  /- 89 -/ .movC 8 6,
  /- 90 -/ .cmpLTC 12 7 8,
  /- 91 -/ .jumpIfC 12 94,
  /- 92 -/ .movC 7 6,
  /- 93 -/ .movC 8 6,
  /- 94 -/ .addC 9 0 0,
  /- 95 -/ .subC 9 9 7,
  /- 96 -/ .addC 9 9 2,
  /- 97 -/ .mulC 9 9 7,
  /- 98 -/ .shrC 9 9 2,
  /- 99 -/ .subC 8 8 7,
  /- 100 -/ .addC 9 9 8,
  /- 101 -/ .loadD 6 9,
  /- 102 -/ .shrD 6 6 13,
  /- 103 -/ .andD 0 4 6,
  /- 104 -/ .constD 1 1,
  /- 105 -/ .andD 0 0 1,
  /- 106 -/ .eqD 12 0 1,
  /- 107 -/ .jumpIfC 12 42,
  /- 108 -/ .jump 113,
  -- next
  /- 109 -/ .addC 4 4 2,
  /- 110 -/ .jump 47,
  -- crossN
  /- 111 -/ .addC 3 3 2,
  /- 112 -/ .jump 44,
  -- polar
  /- 113 -/ .constC 3 0,
  -- polarR
  /- 114 -/ .cmpEQC 12 3 0,
  /- 115 -/ .jumpIfC 12 41,
  /- 116 -/ .movC 4 3,
  -- polarC
  /- 117 -/ .cmpEQC 12 4 0,
  /- 118 -/ .jumpIfC 12 239,
  /- 119 -/ .movC 7 5,
  /- 120 -/ .movC 8 3,
  /- 121 -/ .cmpLTC 12 7 8,
  /- 122 -/ .jumpIfC 12 125,
  /- 123 -/ .movC 7 3,
  /- 124 -/ .movC 8 5,
  /- 125 -/ .addC 9 0 0,
  /- 126 -/ .subC 9 9 7,
  /- 127 -/ .addC 9 9 2,
  /- 128 -/ .mulC 9 9 7,
  /- 129 -/ .shrC 9 9 2,
  /- 130 -/ .subC 8 8 7,
  /- 131 -/ .addC 9 9 8,
  /- 132 -/ .loadD 0 9,
  /- 133 -/ .shrD 0 0 13,
  /- 134 -/ .cmpEQC 12 5 3,
  /- 135 -/ .cmpLTC 12 12 2,
  /- 136 -/ .jumpIfC 12 138,
  /- 137 -/ .addD 0 0 0,
  /- 138 -/ .movC 7 5,
  /- 139 -/ .movC 8 4,
  /- 140 -/ .cmpLTC 12 7 8,
  /- 141 -/ .jumpIfC 12 144,
  /- 142 -/ .movC 7 4,
  /- 143 -/ .movC 8 5,
  /- 144 -/ .addC 9 0 0,
  /- 145 -/ .subC 9 9 7,
  /- 146 -/ .addC 9 9 2,
  /- 147 -/ .mulC 9 9 7,
  /- 148 -/ .shrC 9 9 2,
  /- 149 -/ .subC 8 8 7,
  /- 150 -/ .addC 9 9 8,
  /- 151 -/ .loadD 1 9,
  /- 152 -/ .shrD 1 1 13,
  /- 153 -/ .cmpEQC 12 5 4,
  /- 154 -/ .cmpLTC 12 12 2,
  /- 155 -/ .jumpIfC 12 157,
  /- 156 -/ .addD 1 1 1,
  /- 157 -/ .movC 7 6,
  /- 158 -/ .movC 8 3,
  /- 159 -/ .cmpLTC 12 7 8,
  /- 160 -/ .jumpIfC 12 163,
  /- 161 -/ .movC 7 3,
  /- 162 -/ .movC 8 6,
  /- 163 -/ .addC 9 0 0,
  /- 164 -/ .subC 9 9 7,
  /- 165 -/ .addC 9 9 2,
  /- 166 -/ .mulC 9 9 7,
  /- 167 -/ .shrC 9 9 2,
  /- 168 -/ .subC 8 8 7,
  /- 169 -/ .addC 9 9 8,
  /- 170 -/ .loadD 2 9,
  /- 171 -/ .shrD 2 2 13,
  /- 172 -/ .cmpEQC 12 6 3,
  /- 173 -/ .cmpLTC 12 12 2,
  /- 174 -/ .jumpIfC 12 176,
  /- 175 -/ .addD 2 2 2,
  /- 176 -/ .movC 7 6,
  /- 177 -/ .movC 8 4,
  /- 178 -/ .cmpLTC 12 7 8,
  /- 179 -/ .jumpIfC 12 182,
  /- 180 -/ .movC 7 4,
  /- 181 -/ .movC 8 6,
  /- 182 -/ .addC 9 0 0,
  /- 183 -/ .subC 9 9 7,
  /- 184 -/ .addC 9 9 2,
  /- 185 -/ .mulC 9 9 7,
  /- 186 -/ .shrC 9 9 2,
  /- 187 -/ .subC 8 8 7,
  /- 188 -/ .addC 9 9 8,
  /- 189 -/ .loadD 3 9,
  /- 190 -/ .shrD 3 3 13,
  /- 191 -/ .cmpEQC 12 6 4,
  /- 192 -/ .cmpLTC 12 12 2,
  /- 193 -/ .jumpIfC 12 195,
  /- 194 -/ .addD 3 3 3,
  /- 195 -/ .mulD 7 0 3,
  /- 196 -/ .mulD 3 2 3,
  /- 197 -/ .mulD 2 2 1,
  /- 198 -/ .mulD 1 1 0,
  /- 199 -/ .cmpEQC 12 3 4,
  /- 200 -/ .jumpIfC 12 204,
  /- 201 -/ .addD 7 7 2,
  /- 202 -/ .addD 3 3 3,
  /- 203 -/ .addD 1 1 1,
  /- 204 -/ .mulD 7 7 5,
  /- 205 -/ .mulD 3 3 4,
  /- 206 -/ .mulD 1 1 6,
  /- 207 -/ .subD 7 7 3,
  /- 208 -/ .subD 7 7 1,
  /- 209 -/ .mulD 0 4 6,
  /- 210 -/ .addD 0 0 0,
  /- 211 -/ .addD 0 0 0,
  /- 212 -/ .mulD 1 5 5,
  /- 213 -/ .subD 0 1 0,
  /- 214 -/ .movC 7 3,
  /- 215 -/ .movC 8 4,
  /- 216 -/ .cmpLTC 12 7 8,
  /- 217 -/ .jumpIfC 12 220,
  /- 218 -/ .movC 7 4,
  /- 219 -/ .movC 8 3,
  /- 220 -/ .addC 9 0 0,
  /- 221 -/ .subC 9 9 7,
  /- 222 -/ .addC 9 9 2,
  /- 223 -/ .mulC 9 9 7,
  /- 224 -/ .shrC 9 9 2,
  /- 225 -/ .subC 8 8 7,
  /- 226 -/ .addC 9 9 8,
  /- 227 -/ .loadD 1 9,
  /- 228 -/ .shrD 1 1 13,
  /- 229 -/ .mulD 0 0 1,
  /- 230 -/ .subD 0 0 7,
  /- 231 -/ .shlD 0 0 13,
  /- 232 -/ .shrD 0 0 13,
  /- 233 -/ .constD 1 0,
  /- 234 -/ .eqD 12 0 1,
  /- 235 -/ .cmpLTC 12 12 2,
  /- 236 -/ .jumpIfC 12 42,
  /- 237 -/ .addC 4 4 2,
  /- 238 -/ .jump 117,
  -- polarN
  /- 239 -/ .addC 3 3 2,
  /- 240 -/ .jump 114,
  -- plain
  /- 241 -/ .cmpEQC 12 1 2,
  /- 242 -/ .jumpIfC 12 41,
  -- diag
  /- 243 -/ .constC 3 0,
  -- diagR
  /- 244 -/ .cmpEQC 12 3 0,
  /- 245 -/ .jumpIfC 12 42,
  /- 246 -/ .movC 7 3,
  /- 247 -/ .movC 8 3,
  /- 248 -/ .cmpLTC 12 7 8,
  /- 249 -/ .jumpIfC 12 252,
  /- 250 -/ .movC 7 3,
  /- 251 -/ .movC 8 3,
  /- 252 -/ .addC 9 0 0,
  /- 253 -/ .subC 9 9 7,
  /- 254 -/ .addC 9 9 2,
  /- 255 -/ .mulC 9 9 7,
  /- 256 -/ .shrC 9 9 2,
  /- 257 -/ .subC 8 8 7,
  /- 258 -/ .addC 9 9 8,
  /- 259 -/ .loadD 3 9,
  /- 260 -/ .shrD 3 3 13,
  /- 261 -/ .constD 4 1,
  /- 262 -/ .andD 4 4 3,
  /- 263 -/ .constD 2 0,
  /- 264 -/ .eqD 12 4 2,
  /- 265 -/ .jumpIfC 12 269,
  /- 266 -/ .movC 5 3,
  /- 267 -/ .constD 7 0,
  /- 268 -/ .jump 271,
  -- diagN
  /- 269 -/ .addC 3 3 2,
  /- 270 -/ .jump 244,
  -- target
  /- 271 -/ .constC 3 0,
  -- targetR
  /- 272 -/ .cmpEQC 12 3 0,
  /- 273 -/ .jumpIfC 12 343,
  /- 274 -/ .movC 4 3,
  -- targetC
  /- 275 -/ .cmpEQC 12 4 0,
  /- 276 -/ .jumpIfC 12 341,
  /- 277 -/ .movD 0 3,
  /- 278 -/ .cmpEQC 12 3 5,
  /- 279 -/ .jumpIfC 12 296,
  /- 280 -/ .movC 7 5,
  /- 281 -/ .movC 8 3,
  /- 282 -/ .cmpLTC 12 7 8,
  /- 283 -/ .jumpIfC 12 286,
  /- 284 -/ .movC 7 3,
  /- 285 -/ .movC 8 5,
  /- 286 -/ .addC 9 0 0,
  /- 287 -/ .subC 9 9 7,
  /- 288 -/ .addC 9 9 2,
  /- 289 -/ .mulC 9 9 7,
  /- 290 -/ .shrC 9 9 2,
  /- 291 -/ .subC 8 8 7,
  /- 292 -/ .addC 9 9 8,
  /- 293 -/ .loadD 0 9,
  /- 294 -/ .shrD 0 0 13,
  /- 295 -/ .shrD 0 0 2,
  /- 296 -/ .movD 1 3,
  /- 297 -/ .cmpEQC 12 4 5,
  /- 298 -/ .jumpIfC 12 315,
  /- 299 -/ .movC 7 5,
  /- 300 -/ .movC 8 4,
  /- 301 -/ .cmpLTC 12 7 8,
  /- 302 -/ .jumpIfC 12 305,
  /- 303 -/ .movC 7 4,
  /- 304 -/ .movC 8 5,
  /- 305 -/ .addC 9 0 0,
  /- 306 -/ .subC 9 9 7,
  /- 307 -/ .addC 9 9 2,
  /- 308 -/ .mulC 9 9 7,
  /- 309 -/ .shrC 9 9 2,
  /- 310 -/ .subC 8 8 7,
  /- 311 -/ .addC 9 9 8,
  /- 312 -/ .loadD 1 9,
  /- 313 -/ .shrD 1 1 13,
  /- 314 -/ .shrD 1 1 2,
  /- 315 -/ .mulD 0 0 1,
  /- 316 -/ .cmpEQC 12 3 4,
  /- 317 -/ .jumpIfC 12 319,
  /- 318 -/ .addD 0 0 0,
  /- 319 -/ .movC 7 3,
  /- 320 -/ .movC 8 4,
  /- 321 -/ .cmpLTC 12 7 8,
  /- 322 -/ .jumpIfC 12 325,
  /- 323 -/ .movC 7 4,
  /- 324 -/ .movC 8 3,
  /- 325 -/ .addC 9 0 0,
  /- 326 -/ .subC 9 9 7,
  /- 327 -/ .addC 9 9 2,
  /- 328 -/ .mulC 9 9 7,
  /- 329 -/ .shrC 9 9 2,
  /- 330 -/ .subC 8 8 7,
  /- 331 -/ .addC 9 9 8,
  /- 332 -/ .loadD 1 9,
  /- 333 -/ .shrD 1 1 13,
  /- 334 -/ .mulD 1 1 3,
  /- 335 -/ .subD 0 0 1,
  /- 336 -/ .shlD 0 0 13,
  /- 337 -/ .shrD 0 0 13,
  /- 338 -/ .orD 7 0,
  /- 339 -/ .addC 4 4 2,
  /- 340 -/ .jump 275,
  -- targetN
  /- 341 -/ .addC 3 3 2,
  /- 342 -/ .jump 272,
  -- ctz
  /- 343 -/ .constD 0 0,
  /- 344 -/ .eqD 12 7 0,
  /- 345 -/ .jumpIfC 12 41,
  /- 346 -/ .constC 7 0,
  /- 347 -/ .movC 8 14,
  -- binary
  /- 348 -/ .subC 9 8 7,
  /- 349 -/ .cmpLTC 12 2 9,
  /- 350 -/ .jumpIfC 12 359,
  /- 351 -/ .movC 15 7,
  /- 352 -/ .shrC 9 7 2,
  /- 353 -/ .addC 9 9 9,
  /- 354 -/ .cmpLTC 12 9 7,
  /- 355 -/ .jumpIfC 12 42,
  /- 356 -/ .subC 14 14 15,
  /- 357 -/ .addC 11 13 15,
  /- 358 -/ .jump 369,
  -- mid
  /- 359 -/ .shrC 9 9 2,
  /- 360 -/ .addC 10 7 9,
  /- 361 -/ .shrD 0 7 10,
  /- 362 -/ .shlD 0 0 10,
  /- 363 -/ .eqD 12 0 7,
  /- 364 -/ .jumpIfC 12 367,
  /- 365 -/ .movC 8 10,
  /- 366 -/ .jump 348,
  -- low
  /- 367 -/ .movC 7 10,
  /- 368 -/ .jump 348,
  -- pivot
  /- 369 -/ .constC 3 0,
  -- pivotR
  /- 370 -/ .cmpEQC 12 3 0,
  /- 371 -/ .jumpIfC 12 42,
  /- 372 -/ .movD 0 3,
  /- 373 -/ .cmpEQC 12 3 5,
  /- 374 -/ .jumpIfC 12 391,
  /- 375 -/ .movC 7 5,
  /- 376 -/ .movC 8 3,
  /- 377 -/ .cmpLTC 12 7 8,
  /- 378 -/ .jumpIfC 12 381,
  /- 379 -/ .movC 7 3,
  /- 380 -/ .movC 8 5,
  /- 381 -/ .addC 9 0 0,
  /- 382 -/ .subC 9 9 7,
  /- 383 -/ .addC 9 9 2,
  /- 384 -/ .mulC 9 9 7,
  /- 385 -/ .shrC 9 9 2,
  /- 386 -/ .subC 8 8 7,
  /- 387 -/ .addC 9 9 8,
  /- 388 -/ .loadD 0 9,
  /- 389 -/ .shrD 0 0 13,
  /- 390 -/ .shrD 0 0 2,
  /- 391 -/ .movD 1 3,
  /- 392 -/ .cmpEQC 12 3 5,
  /- 393 -/ .jumpIfC 12 410,
  /- 394 -/ .movC 7 5,
  /- 395 -/ .movC 8 3,
  /- 396 -/ .cmpLTC 12 7 8,
  /- 397 -/ .jumpIfC 12 400,
  /- 398 -/ .movC 7 3,
  /- 399 -/ .movC 8 5,
  /- 400 -/ .addC 9 0 0,
  /- 401 -/ .subC 9 9 7,
  /- 402 -/ .addC 9 9 2,
  /- 403 -/ .mulC 9 9 7,
  /- 404 -/ .shrC 9 9 2,
  /- 405 -/ .subC 8 8 7,
  /- 406 -/ .addC 9 9 8,
  /- 407 -/ .loadD 1 9,
  /- 408 -/ .shrD 1 1 13,
  /- 409 -/ .shrD 1 1 2,
  /- 410 -/ .mulD 0 0 1,
  /- 411 -/ .cmpEQC 12 3 3,
  /- 412 -/ .jumpIfC 12 414,
  /- 413 -/ .addD 0 0 0,
  /- 414 -/ .movC 7 3,
  /- 415 -/ .movC 8 3,
  /- 416 -/ .cmpLTC 12 7 8,
  /- 417 -/ .jumpIfC 12 420,
  /- 418 -/ .movC 7 3,
  /- 419 -/ .movC 8 3,
  /- 420 -/ .addC 9 0 0,
  /- 421 -/ .subC 9 9 7,
  /- 422 -/ .addC 9 9 2,
  /- 423 -/ .mulC 9 9 7,
  /- 424 -/ .shrC 9 9 2,
  /- 425 -/ .subC 8 8 7,
  /- 426 -/ .addC 9 9 8,
  /- 427 -/ .loadD 1 9,
  /- 428 -/ .shrD 1 1 13,
  /- 429 -/ .mulD 1 1 3,
  /- 430 -/ .subD 0 0 1,
  /- 431 -/ .shlD 0 0 13,
  /- 432 -/ .shrD 0 0 13,
  /- 433 -/ .shrD 0 0 15,
  /- 434 -/ .constD 4 1,
  /- 435 -/ .andD 4 4 0,
  /- 436 -/ .constD 2 0,
  /- 437 -/ .eqD 12 4 2,
  /- 438 -/ .jumpIfC 12 447,
  /- 439 -/ .movD 7 0,
  /- 440 -/ .movC 6 3,
  /- 441 -/ .constD 1 7,
  /- 442 -/ .andD 0 0 1,
  /- 443 -/ .constD 1 1,
  /- 444 -/ .eqD 12 0 1,
  /- 445 -/ .jumpIfC 12 449,
  /- 446 -/ .jump 42,
  -- pivotN
  /- 447 -/ .addC 3 3 2,
  /- 448 -/ .jump 370,
  -- square
  /- 449 -/ .constC 3 0,
  -- squareR
  /- 450 -/ .cmpEQC 12 3 0,
  /- 451 -/ .jumpIfC 12 41,
  /- 452 -/ .movC 4 3,
  -- squareC
  /- 453 -/ .cmpEQC 12 4 0,
  /- 454 -/ .jumpIfC 12 793,
  /- 455 -/ .cmpEQC 12 14 2,
  /- 456 -/ .jumpIfC 12 523,
  /- 457 -/ .cmpEQC 12 6 3,
  /- 458 -/ .jumpIfC 12 523,
  /- 459 -/ .movD 0 3,
  /- 460 -/ .cmpEQC 12 6 5,
  /- 461 -/ .jumpIfC 12 478,
  /- 462 -/ .movC 7 5,
  /- 463 -/ .movC 8 6,
  /- 464 -/ .cmpLTC 12 7 8,
  /- 465 -/ .jumpIfC 12 468,
  /- 466 -/ .movC 7 6,
  /- 467 -/ .movC 8 5,
  /- 468 -/ .addC 9 0 0,
  /- 469 -/ .subC 9 9 7,
  /- 470 -/ .addC 9 9 2,
  /- 471 -/ .mulC 9 9 7,
  /- 472 -/ .shrC 9 9 2,
  /- 473 -/ .subC 8 8 7,
  /- 474 -/ .addC 9 9 8,
  /- 475 -/ .loadD 0 9,
  /- 476 -/ .shrD 0 0 13,
  /- 477 -/ .shrD 0 0 2,
  /- 478 -/ .movD 1 3,
  /- 479 -/ .cmpEQC 12 3 5,
  /- 480 -/ .jumpIfC 12 497,
  /- 481 -/ .movC 7 5,
  /- 482 -/ .movC 8 3,
  /- 483 -/ .cmpLTC 12 7 8,
  /- 484 -/ .jumpIfC 12 487,
  /- 485 -/ .movC 7 3,
  /- 486 -/ .movC 8 5,
  /- 487 -/ .addC 9 0 0,
  /- 488 -/ .subC 9 9 7,
  /- 489 -/ .addC 9 9 2,
  /- 490 -/ .mulC 9 9 7,
  /- 491 -/ .shrC 9 9 2,
  /- 492 -/ .subC 8 8 7,
  /- 493 -/ .addC 9 9 8,
  /- 494 -/ .loadD 1 9,
  /- 495 -/ .shrD 1 1 13,
  /- 496 -/ .shrD 1 1 2,
  /- 497 -/ .mulD 0 0 1,
  /- 498 -/ .cmpEQC 12 6 3,
  /- 499 -/ .jumpIfC 12 501,
  /- 500 -/ .addD 0 0 0,
  /- 501 -/ .movC 7 6,
  /- 502 -/ .movC 8 3,
  /- 503 -/ .cmpLTC 12 7 8,
  /- 504 -/ .jumpIfC 12 507,
  /- 505 -/ .movC 7 3,
  /- 506 -/ .movC 8 6,
  /- 507 -/ .addC 9 0 0,
  /- 508 -/ .subC 9 9 7,
  /- 509 -/ .addC 9 9 2,
  /- 510 -/ .mulC 9 9 7,
  /- 511 -/ .shrC 9 9 2,
  /- 512 -/ .subC 8 8 7,
  /- 513 -/ .addC 9 9 8,
  /- 514 -/ .loadD 1 9,
  /- 515 -/ .shrD 1 1 13,
  /- 516 -/ .mulD 1 1 3,
  /- 517 -/ .subD 0 0 1,
  /- 518 -/ .shlD 0 0 13,
  /- 519 -/ .shrD 0 0 13,
  /- 520 -/ .shrD 0 0 15,
  /- 521 -/ .shrD 0 0 2,
  /- 522 -/ .jump 585,
  /- 523 -/ .movD 0 3,
  /- 524 -/ .cmpEQC 12 3 5,
  /- 525 -/ .jumpIfC 12 542,
  /- 526 -/ .movC 7 5,
  /- 527 -/ .movC 8 3,
  /- 528 -/ .cmpLTC 12 7 8,
  /- 529 -/ .jumpIfC 12 532,
  /- 530 -/ .movC 7 3,
  /- 531 -/ .movC 8 5,
  /- 532 -/ .addC 9 0 0,
  /- 533 -/ .subC 9 9 7,
  /- 534 -/ .addC 9 9 2,
  /- 535 -/ .mulC 9 9 7,
  /- 536 -/ .shrC 9 9 2,
  /- 537 -/ .subC 8 8 7,
  /- 538 -/ .addC 9 9 8,
  /- 539 -/ .loadD 0 9,
  /- 540 -/ .shrD 0 0 13,
  /- 541 -/ .shrD 0 0 2,
  /- 542 -/ .movD 1 3,
  /- 543 -/ .cmpEQC 12 3 5,
  /- 544 -/ .jumpIfC 12 561,
  /- 545 -/ .movC 7 5,
  /- 546 -/ .movC 8 3,
  /- 547 -/ .cmpLTC 12 7 8,
  /- 548 -/ .jumpIfC 12 551,
  /- 549 -/ .movC 7 3,
  /- 550 -/ .movC 8 5,
  /- 551 -/ .addC 9 0 0,
  /- 552 -/ .subC 9 9 7,
  /- 553 -/ .addC 9 9 2,
  /- 554 -/ .mulC 9 9 7,
  /- 555 -/ .shrC 9 9 2,
  /- 556 -/ .subC 8 8 7,
  /- 557 -/ .addC 9 9 8,
  /- 558 -/ .loadD 1 9,
  /- 559 -/ .shrD 1 1 13,
  /- 560 -/ .shrD 1 1 2,
  /- 561 -/ .mulD 0 0 1,
  /- 562 -/ .cmpEQC 12 3 3,
  /- 563 -/ .jumpIfC 12 565,
  /- 564 -/ .addD 0 0 0,
  /- 565 -/ .movC 7 3,
  /- 566 -/ .movC 8 3,
  /- 567 -/ .cmpLTC 12 7 8,
  /- 568 -/ .jumpIfC 12 571,
  /- 569 -/ .movC 7 3,
  /- 570 -/ .movC 8 3,
  /- 571 -/ .addC 9 0 0,
  /- 572 -/ .subC 9 9 7,
  /- 573 -/ .addC 9 9 2,
  /- 574 -/ .mulC 9 9 7,
  /- 575 -/ .shrC 9 9 2,
  /- 576 -/ .subC 8 8 7,
  /- 577 -/ .addC 9 9 8,
  /- 578 -/ .loadD 1 9,
  /- 579 -/ .shrD 1 1 13,
  /- 580 -/ .mulD 1 1 3,
  /- 581 -/ .subD 0 0 1,
  /- 582 -/ .shlD 0 0 13,
  /- 583 -/ .shrD 0 0 13,
  /- 584 -/ .shrD 0 0 15,
  /- 585 -/ .movD 5 0,
  /- 586 -/ .cmpEQC 12 14 2,
  /- 587 -/ .jumpIfC 12 654,
  /- 588 -/ .cmpEQC 12 6 4,
  /- 589 -/ .jumpIfC 12 654,
  /- 590 -/ .movD 0 3,
  /- 591 -/ .cmpEQC 12 6 5,
  /- 592 -/ .jumpIfC 12 609,
  /- 593 -/ .movC 7 5,
  /- 594 -/ .movC 8 6,
  /- 595 -/ .cmpLTC 12 7 8,
  /- 596 -/ .jumpIfC 12 599,
  /- 597 -/ .movC 7 6,
  /- 598 -/ .movC 8 5,
  /- 599 -/ .addC 9 0 0,
  /- 600 -/ .subC 9 9 7,
  /- 601 -/ .addC 9 9 2,
  /- 602 -/ .mulC 9 9 7,
  /- 603 -/ .shrC 9 9 2,
  /- 604 -/ .subC 8 8 7,
  /- 605 -/ .addC 9 9 8,
  /- 606 -/ .loadD 0 9,
  /- 607 -/ .shrD 0 0 13,
  /- 608 -/ .shrD 0 0 2,
  /- 609 -/ .movD 1 3,
  /- 610 -/ .cmpEQC 12 4 5,
  /- 611 -/ .jumpIfC 12 628,
  /- 612 -/ .movC 7 5,
  /- 613 -/ .movC 8 4,
  /- 614 -/ .cmpLTC 12 7 8,
  /- 615 -/ .jumpIfC 12 618,
  /- 616 -/ .movC 7 4,
  /- 617 -/ .movC 8 5,
  /- 618 -/ .addC 9 0 0,
  /- 619 -/ .subC 9 9 7,
  /- 620 -/ .addC 9 9 2,
  /- 621 -/ .mulC 9 9 7,
  /- 622 -/ .shrC 9 9 2,
  /- 623 -/ .subC 8 8 7,
  /- 624 -/ .addC 9 9 8,
  /- 625 -/ .loadD 1 9,
  /- 626 -/ .shrD 1 1 13,
  /- 627 -/ .shrD 1 1 2,
  /- 628 -/ .mulD 0 0 1,
  /- 629 -/ .cmpEQC 12 6 4,
  /- 630 -/ .jumpIfC 12 632,
  /- 631 -/ .addD 0 0 0,
  /- 632 -/ .movC 7 6,
  /- 633 -/ .movC 8 4,
  /- 634 -/ .cmpLTC 12 7 8,
  /- 635 -/ .jumpIfC 12 638,
  /- 636 -/ .movC 7 4,
  /- 637 -/ .movC 8 6,
  /- 638 -/ .addC 9 0 0,
  /- 639 -/ .subC 9 9 7,
  /- 640 -/ .addC 9 9 2,
  /- 641 -/ .mulC 9 9 7,
  /- 642 -/ .shrC 9 9 2,
  /- 643 -/ .subC 8 8 7,
  /- 644 -/ .addC 9 9 8,
  /- 645 -/ .loadD 1 9,
  /- 646 -/ .shrD 1 1 13,
  /- 647 -/ .mulD 1 1 3,
  /- 648 -/ .subD 0 0 1,
  /- 649 -/ .shlD 0 0 13,
  /- 650 -/ .shrD 0 0 13,
  /- 651 -/ .shrD 0 0 15,
  /- 652 -/ .shrD 0 0 2,
  /- 653 -/ .jump 716,
  /- 654 -/ .movD 0 3,
  /- 655 -/ .cmpEQC 12 4 5,
  /- 656 -/ .jumpIfC 12 673,
  /- 657 -/ .movC 7 5,
  /- 658 -/ .movC 8 4,
  /- 659 -/ .cmpLTC 12 7 8,
  /- 660 -/ .jumpIfC 12 663,
  /- 661 -/ .movC 7 4,
  /- 662 -/ .movC 8 5,
  /- 663 -/ .addC 9 0 0,
  /- 664 -/ .subC 9 9 7,
  /- 665 -/ .addC 9 9 2,
  /- 666 -/ .mulC 9 9 7,
  /- 667 -/ .shrC 9 9 2,
  /- 668 -/ .subC 8 8 7,
  /- 669 -/ .addC 9 9 8,
  /- 670 -/ .loadD 0 9,
  /- 671 -/ .shrD 0 0 13,
  /- 672 -/ .shrD 0 0 2,
  /- 673 -/ .movD 1 3,
  /- 674 -/ .cmpEQC 12 4 5,
  /- 675 -/ .jumpIfC 12 692,
  /- 676 -/ .movC 7 5,
  /- 677 -/ .movC 8 4,
  /- 678 -/ .cmpLTC 12 7 8,
  /- 679 -/ .jumpIfC 12 682,
  /- 680 -/ .movC 7 4,
  /- 681 -/ .movC 8 5,
  /- 682 -/ .addC 9 0 0,
  /- 683 -/ .subC 9 9 7,
  /- 684 -/ .addC 9 9 2,
  /- 685 -/ .mulC 9 9 7,
  /- 686 -/ .shrC 9 9 2,
  /- 687 -/ .subC 8 8 7,
  /- 688 -/ .addC 9 9 8,
  /- 689 -/ .loadD 1 9,
  /- 690 -/ .shrD 1 1 13,
  /- 691 -/ .shrD 1 1 2,
  /- 692 -/ .mulD 0 0 1,
  /- 693 -/ .cmpEQC 12 4 4,
  /- 694 -/ .jumpIfC 12 696,
  /- 695 -/ .addD 0 0 0,
  /- 696 -/ .movC 7 4,
  /- 697 -/ .movC 8 4,
  /- 698 -/ .cmpLTC 12 7 8,
  /- 699 -/ .jumpIfC 12 702,
  /- 700 -/ .movC 7 4,
  /- 701 -/ .movC 8 4,
  /- 702 -/ .addC 9 0 0,
  /- 703 -/ .subC 9 9 7,
  /- 704 -/ .addC 9 9 2,
  /- 705 -/ .mulC 9 9 7,
  /- 706 -/ .shrC 9 9 2,
  /- 707 -/ .subC 8 8 7,
  /- 708 -/ .addC 9 9 8,
  /- 709 -/ .loadD 1 9,
  /- 710 -/ .shrD 1 1 13,
  /- 711 -/ .mulD 1 1 3,
  /- 712 -/ .subD 0 0 1,
  /- 713 -/ .shlD 0 0 13,
  /- 714 -/ .shrD 0 0 13,
  /- 715 -/ .shrD 0 0 15,
  /- 716 -/ .movD 6 0,
  /- 717 -/ .movD 0 3,
  /- 718 -/ .cmpEQC 12 3 5,
  /- 719 -/ .jumpIfC 12 736,
  /- 720 -/ .movC 7 5,
  /- 721 -/ .movC 8 3,
  /- 722 -/ .cmpLTC 12 7 8,
  /- 723 -/ .jumpIfC 12 726,
  /- 724 -/ .movC 7 3,
  /- 725 -/ .movC 8 5,
  /- 726 -/ .addC 9 0 0,
  /- 727 -/ .subC 9 9 7,
  /- 728 -/ .addC 9 9 2,
  /- 729 -/ .mulC 9 9 7,
  /- 730 -/ .shrC 9 9 2,
  /- 731 -/ .subC 8 8 7,
  /- 732 -/ .addC 9 9 8,
  /- 733 -/ .loadD 0 9,
  /- 734 -/ .shrD 0 0 13,
  /- 735 -/ .shrD 0 0 2,
  /- 736 -/ .movD 1 3,
  /- 737 -/ .cmpEQC 12 4 5,
  /- 738 -/ .jumpIfC 12 755,
  /- 739 -/ .movC 7 5,
  /- 740 -/ .movC 8 4,
  /- 741 -/ .cmpLTC 12 7 8,
  /- 742 -/ .jumpIfC 12 745,
  /- 743 -/ .movC 7 4,
  /- 744 -/ .movC 8 5,
  /- 745 -/ .addC 9 0 0,
  /- 746 -/ .subC 9 9 7,
  /- 747 -/ .addC 9 9 2,
  /- 748 -/ .mulC 9 9 7,
  /- 749 -/ .shrC 9 9 2,
  /- 750 -/ .subC 8 8 7,
  /- 751 -/ .addC 9 9 8,
  /- 752 -/ .loadD 1 9,
  /- 753 -/ .shrD 1 1 13,
  /- 754 -/ .shrD 1 1 2,
  /- 755 -/ .mulD 0 0 1,
  /- 756 -/ .cmpEQC 12 3 4,
  /- 757 -/ .jumpIfC 12 759,
  /- 758 -/ .addD 0 0 0,
  /- 759 -/ .movC 7 3,
  /- 760 -/ .movC 8 4,
  /- 761 -/ .cmpLTC 12 7 8,
  /- 762 -/ .jumpIfC 12 765,
  /- 763 -/ .movC 7 4,
  /- 764 -/ .movC 8 3,
  /- 765 -/ .addC 9 0 0,
  /- 766 -/ .subC 9 9 7,
  /- 767 -/ .addC 9 9 2,
  /- 768 -/ .mulC 9 9 7,
  /- 769 -/ .shrC 9 9 2,
  /- 770 -/ .subC 8 8 7,
  /- 771 -/ .addC 9 9 8,
  /- 772 -/ .loadD 1 9,
  /- 773 -/ .shrD 1 1 13,
  /- 774 -/ .mulD 1 1 3,
  /- 775 -/ .subD 0 0 1,
  /- 776 -/ .shlD 0 0 13,
  /- 777 -/ .shrD 0 0 13,
  /- 778 -/ .shrD 0 0 15,
  /- 779 -/ .mulD 0 0 7,
  /- 780 -/ .mulD 5 5 6,
  /- 781 -/ .cmpEQC 12 3 4,
  /- 782 -/ .jumpIfC 12 784,
  /- 783 -/ .addD 5 5 5,
  /- 784 -/ .subD 0 0 5,
  /- 785 -/ .shlD 0 0 11,
  /- 786 -/ .shrD 0 0 11,
  /- 787 -/ .constD 4 0,
  /- 788 -/ .eqD 12 0 4,
  /- 789 -/ .cmpLTC 12 12 2,
  /- 790 -/ .jumpIfC 12 42,
  /- 791 -/ .addC 4 4 2,
  /- 792 -/ .jump 453,
  -- squareN
  /- 793 -/ .addC 3 3 2,
  /- 794 -/ .jump 450
]

def prog (pc : ℕ) : Instr :=
  if pc < 37 then ramInstrAt pc else code[pc - 37]?.getD .faultI

set_option maxRecDepth 4096 in
theorem code_size : code.size = 758 := by rfl


private def safe : Instr → Bool
  | .storeD .. => false
  | .jump t | .jumpIfC _ t => decide (t < 795)
  | _ => true

set_option maxRecDepth 4096 in
private theorem codeSafe : code.toList.all safe = true := by decide

private theorem safeProg (pc : ℕ) : safe (prog pc) = true := by
  unfold prog
  split
  · exact (show ∀ i, i < 37 → safe (ramInstrAt i) = true by decide) pc ‹_›
  · by_cases h : pc - 37 < code.size
    · rw [getElem?_pos code (pc - 37) h]
      exact List.all_eq_true.mp codeSafe _ (show code[pc - 37] ∈ code.toList by simp)
    · rw [getElem?_neg code (pc - 37) h]
      rfl

theorem noStores {n w : ℕ} (x : RamState n w) (t : ℕ) :
    storeAddrsAt prog t x = [] := by
  apply storeAddrsAt_eq_nil
  intro k _ c d he
  have h := safeProg (runStepsAt prog k x).pc
  rw [he] at h
  contradiction

private theorem prefixTransfer {n w : ℕ} (x : RamState n w) (k : ℕ)
    (hp : (runStepsAt ramInstrAt k x).pc ≤ 37)
    (hs : (runStepsAt ramInstrAt k x).st = .running) :
    runStepsAt prog k x = runStepsAt ramInstrAt k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runStepsAt_succ', runStepsAt_succ']
    rw [runStepsAt_succ'] at hp hs
    generalize runStepsAt ramInstrAt k x = y at *
    have hr : y.st = .running := by
      by_contra h
      rw [stepAt_of_not_running h] at hs
      contradiction
    have hl : y.pc < 37 := by
      by_contra! h
      have hbad : ∀ i, i < 71 → 37 ≤ i → 37 < (match ramInstrAt i with
          | .jump j | .jumpIfC _ j => j
          | _ => 38) := by decide
      have hi : y.pc < 71 := by
        by_contra! hi
        have hf : ramInstrAt y.pc = .faultI := by
          unfold ramInstrAt
          split <;> first | rfl | omega
        simp [stepAt, hr, hf, ramFaultedState] at hs
      have ht := hbad y.pc hi h
      unfold stepAt at hp hs
      rw [ite_eq_left hr] at hp hs
      cases he : ramInstrAt y.pc <;> rw [he] at ht hp hs <;>
        simp only [ramNextPc, ramFaultedState] at hp hs <;>
        (try split_ifs at hp hs) <;> simp_all only [] <;> first | contradiction | omega
    rw [ih hl.le hr]
    unfold stepAt
    rw [show prog y.pc = ramInstrAt y.pc by simp [prog, hl]]

theorem contentPrefix {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    ∃ k y, k ≤ 14 + 9*n + 6*triangular n + 11*Nat.clog 2 w ∧
      runStepsAt prog k (ramInitState n w (packedInput Q)) = y ∧
      y.pc = 37 ∧ y.st = .running ∧ y.ctrl rE = formContent Q ∧
      y.ctrl rN = n ∧ y.ctrl rW = w ∧ y.ctrl rOne = 1 ∧
      y.input = packedInput Q ∧ y.output = [] ∧ CtrlBounded y := by
  obtain ⟨y1, accB, hs1, hypc1, hyst1, hyAcc1, hyAccVal1, hyZero1, hyOne1,
    hyAddr1, hyI1, hycursor1, hyN1, hyW1, hyOneR1, hyinput1, hyout1, hybd1,
    hyloads1, hyStoresI, hyMinI⟩ :=
    ramScan_correct Q hn hw
  obtain ⟨steps2, y2, hle2, hy2, hypc2, hyst2, hyE2, hyN2, hyW2, hyOne2,
    hyAcc2, hyOne2D, hyZero2D, hyAddr2, hyinput2, hyout2, hybd2, hyloads2, hyStores2, hyMin2⟩ :=
    ramCTZ_correct accB y1 hyst1 hypc1 hyAcc1 hyZero1 hyN1 hyW1 hyOneR1
      hyout1 hybd1
  have hE2 : y2.ctrl rE = formContent Q := by
    rw [hyE2, hyAccVal1]
    rfl

  let k := 4 + 9*n + 6*triangular n + steps2
  have heq : runStepsAt ramInstrAt k (ramInitState n w (packedInput Q)) = y2 := by
    unfold k
    rw [runStepsAt_add, hs1, hy2]
  refine ⟨k, y2, by unfold k; omega, ?_, hypc2, hyst2, hE2, hyN2, hyW2, hyOne2,
    hyinput2.trans hyinput1, hyout2, hybd2⟩
  exact (prefixTransfer _ k (by rw [heq, hypc2]; exact le_rfl) (by rw [heq, hyst2])).trans heq

theorem storage {n w : ℕ} (input : List (BitVec w)) (t : ℕ) :
    let y := runStepsAt prog t (ramInitState n w input)
    CtrlBounded y ∧ y.pc ≤ 795 ∧ ramControlWord y < ctrlBound n w ∧
      y.input = input ∧ y.output = [] ∧ ramAuxWords = 25 := by
  let x := ramInitState n w input
  have inv : ∀ k, CtrlBounded (runStepsAt prog k x) ∧ (runStepsAt prog k x).pc ≤ 795 := by
    intro k
    induction k with
    | zero => exact ⟨ramInitState_ctrlBounded n w input, Nat.zero_le _⟩
    | succ k ih =>
      rw [runStepsAt_succ']
      generalize runStepsAt prog k x = y at *
      by_cases hr : y.st = .running
      · refine ⟨stepAt_ctrlBounded ih.1 hr, ?_⟩
        have h := safeProg y.pc
        by_cases he : y.pc = 795
        · have hf : prog y.pc = .faultI := by
            unfold prog
            rw [he, ite_eq_right (by decide), getElem?_neg code (795-37) (by rw [code_size]; decide)]
            rfl
          rw [stepAt, ite_eq_left hr, hf]; exact ih.2
        have hl := ih.2
        unfold stepAt
        rw [ite_eq_left hr]
        cases hi : prog y.pc <;> rw [hi] at h <;> simp [safe] at h <;>
          dsimp only <;> (try split_ifs) <;>
          first | exact h.le | exact hl | (show y.pc + 1 ≤ 795; omega)
      · rw [stepAt_of_not_running hr]
        exact ih
  obtain ⟨hc, hp⟩ := inv t
  refine ⟨hc, hp, ?_, runStepsAt_input _ _ _, ?_, rfl⟩
  · have hb := le_8192_ctrlBound n w
    have hs := statusCode_le (runStepsAt prog t x).st
    change (runStepsAt prog t x).pc * 4 + statusCode (runStepsAt prog t x).st < _
    omega
  · exact runStepsAt_output_of_storeAddrsAt_eq_nil t x (noStores x t)

set_option maxRecDepth 4096 in
private theorem dispatchCode :
    prog 37 = .cmpEQC rCond rE rW ∧ prog 38 = .jumpIfC rCond 41 ∧
    prog 39 = .subC rM rW rE ∧ prog 40 = .jump 43 ∧
    prog 41 = .haltZ ∧ prog 42 = .haltA := by decide

theorem dispatch {n w : ℕ} (y : RamState n w)
    (hp : y.pc = 37) (hs : y.st = .running) (he : y.ctrl rE ≤ y.ctrl rW) :
    (y.ctrl rE = y.ctrl rW → (runStepsAt prog 3 y).st = .exitZero) ∧
    (y.ctrl rE ≠ y.ctrl rW →
      let z := runStepsAt prog 4 y
      z.pc = 43 ∧ z.st = .running ∧ z.ctrl rM = y.ctrl rW - y.ctrl rE ∧
      z.ctrl rE = y.ctrl rE ∧ z.ctrl rN = y.ctrl rN ∧ z.ctrl rW = y.ctrl rW ∧
      z.ctrl rOne = y.ctrl rOne ∧ z.input = y.input) := by
  obtain ⟨a,b,c,d,e,_⟩ := dispatchCode
  have h : runStepsAt prog 2 y =
      { y with pc := if y.ctrl rE = y.ctrl rW then 41 else 39, ctrl := Function.update y.ctrl rCond (if y.ctrl rE = y.ctrl rW then 1 else 0) } := by
    rw [runStepsAt_succ, runStepsAt_succ, runStepsAt_zero,
      stepAt_cmpEQC (prog := prog) (cd := rCond) (ca := rE) (cb := rW) hs (by rw [hp]; exact a), hp, stepAt_jumpIfC (s := { y with pc := 38, ctrl := Function.update y.ctrl rCond (if y.ctrl rE = y.ctrl rW then 1 else 0) }) hs b]
    by_cases ht : y.ctrl rE = y.ctrl rW <;> simp [ht]
  constructor
  · intro hz
    rw [runStepsAt_succ', h, ite_eq_left hz]
    simp only [stepAt, hs, ↓reduceIte, e]
  · intro ha
    dsimp only
    rw [runStepsAt_succ', runStepsAt_succ', h, ite_eq_right ha]
    let z : RamState n w := { y with pc := 39, ctrl := Function.update y.ctrl rCond (if y.ctrl rE = y.ctrl rW then 1 else 0) }
    have hz : z.ctrl rE ≤ z.ctrl rW := he
    let u : RamState n w := { z with pc := 40, ctrl := Function.update z.ctrl rM (z.ctrl rW - z.ctrl rE) }
    have hu : stepAt prog z = u := stepAt_subC (s := z) hs c hz
    have hj : stepAt prog u = { u with pc := 43 } := stepAt_jump (s := u) hs d
    rw [hu, hj]
    exact ⟨rfl, hs, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Continuous execution through the zero decision or to the first cross scan.
The active suffix is executable, but its correctness is not assumed here. -/
theorem front_correct {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    ∃ t y, t ≤ 18 + 9*n + 6*triangular n + 11*Nat.clog 2 w ∧
      runStepsAt prog t (ramInitState n w (packedInput Q)) = y ∧
      storeAddrsAt prog t (ramInitState n w (packedInput Q)) = [] ∧
      y.input = packedInput Q ∧ y.output = [] ∧
      (if formContent Q = w then y.st = .exitZero ∧ decideRankOne Q = true
       else y.pc = 43 ∧ y.st = .running ∧ y.ctrl rM = w - formContent Q ∧
            y.ctrl rE = formContent Q ∧ y.ctrl rN = n ∧ y.ctrl rW = w ∧ y.ctrl rOne = 1) := by
  obtain ⟨k, y, hk, hr, hp, hs, he, hn', hw', ho, _, _, _⟩ := contentPrefix hn hw Q
  obtain ⟨hz, ha⟩ := dispatch y hp hs (by rw [he, hw']; exact formContent_le_width Q)
  let t := k + if formContent Q = w then 3 else 4
  let input := packedInput Q
  obtain ⟨_, _, _, hi, hout, _⟩ := storage (n := n) input t
  refine ⟨t, _, by unfold t; split <;> omega, rfl, noStores _ _, hi, hout, ?_⟩
  unfold t
  rw [runStepsAt_add, hr]
  split
  next h => exact ⟨hz (by rw [he, hw', h]), by simp [decideRankOne, h]⟩
  next h =>
    obtain ⟨a,b,c,d,e,f,g,_⟩ := ha (by rw [he, hw']; exact h)
    exact ⟨a,b,by rw [c, hw', he],d.trans he,e.trans hn',f.trans hw',g.trans ho⟩

end Dyadic.RamRootFree
