module

public import Dyadic.RankOne.RamProgram
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Parameter program layout

The combined program `ramInstrAt2` conservatively extends the content program:
labels `< 71` are exactly `ramInstrAt` (the zero path and all content theorems
are preserved verbatim), and the parameter body occupies labels `≥ 71`. The
absorbing content `exitActive` state is linked to the body by the charged
one-step handoff of `Dyadic.RamSolverContent.ramActive_handoff_state`
(restart at label `71 = ramProgLen`, running status); no step is ever taken
from a terminal state.

Register allocation for the body (same fixed banks as the content program: 8 data, 16
control; the 25-word footprint is unchanged):

* data: `dAcc` = Newton `A`, `dCell` = Newton `B`, `dX` = Newton `C`,
  `dSh1` = Newton `t`, `dOne` = Newton `u`, `dZero` = zero scratch,
  `dOut` = residual/temp, `dTmp` = temp.
* control: `rN` = `n`, `rW` = `w`, `rOne` = 1, `rE` = content `e`,
  `rM` = logical width `k`, `rCursor` = count-loop current width,
  `rHi` = completed rounds, `rLo` = remaining rounds, `rMid` = `w - k`
  (truncate shift), `rTmp2` = literal scratch, `rCond` = flags,
  `rDiff` = Newton call return tag, `rI`/`rRowEnd`/`rAddr`/`rTmp` =
  index/address scratch for later blocks.

The Newton block (labels 71–131) is a single inlined copy; callers set the
return tag in `rDiff` before jumping to label 71, and the exit dispatch at
label 131 jumps to `pcNewtonDispatch`, which selects the caller's continuation. -/

/-- Entry label of the coupled Newton block. -/
def pcNewton : ℕ := 71

/-- Exit label of the coupled Newton block (jump to the return dispatch). -/
def pcNewtonExit : ℕ := 131

/-- Total labels of the combined content and parameter program. -/
def progLen2 : ℕ := 760

/-- Newton return dispatch (labels 364–370): on return tag `rDiff` =
0/1/2 jump to the three Newton callers' continuations at 372/373/374.
(Label 363 is the squareTarget segment exit.) -/
def pcNewtonDispatch : ℕ := 364
def pcRet0 : ℕ := 372
def pcRet1 : ℕ := 373
def pcRet2 : ℕ := 374

/-- Parameter-selection (active input) entry label. -/
def pcDEntry : ℕ := 375

/-- Entry label of the relocated random-access load block (labels 132–148:
the content block at 54–70 shifted by 78). -/
def pcRand2 : ℕ := 132
def pcRand2Calc : ℕ := 140
def pcRand2End : ℕ := 148

/-- Parameter instructions below label 300. The table is split into bounded
dispatch blocks so constant fetch proofs do not unfold the entire program. -/
def ramBody2Before300 (pc : ℕ) : Instr :=
  if pc < 192 then
    if pc < 128 then
      if pc < 96 then
        match pc with
          | 71 => .movC rCursor rM
          | 72 => .constC rHi 0
          | 73 => .constC rTmp2 1
          | 74 => .cmpLTC rCond rTmp2 rCursor
          | 75 => .jumpIfC rCond 77
          | 76 => .jump 81
          | 77 => .addC rCursor rCursor rOne
          | 78 => .shrC rCursor rCursor rOne
          | 79 => .addC rHi rHi rOne
          | 80 => .jump 73
          | 81 => .constD dTmp 1
          | 82 => .andD dSh1 dX dTmp
          | 83 => .constD dOne 1
          | 84 => .movC rLo rHi
          | 85 => .constC rTmp2 0
          | 86 => .cmpLTC rCond rTmp2 rLo
          | 87 => .jumpIfC rCond 89
          | 88 => .jump pcNewtonExit
          | 89 => .mulD dOut dAcc dSh1
          | 90 => .shlD dOut dOut rMid
          | 91 => .shrD dOut dOut rMid
          | 92 => .mulD dOut dOut dSh1
          | 93 => .shlD dOut dOut rMid
          | 94 => .shrD dOut dOut rMid
          | 95 => .mulD dTmp dCell dSh1
          | _ => .faultI
      else
        match pc with
          | 96 => .shlD dTmp dTmp rMid
          | 97 => .shrD dTmp dTmp rMid
          | 98 => .addD dOut dOut dTmp
          | 99 => .shlD dOut dOut rMid
          | 100 => .shrD dOut dOut rMid
          | 101 => .addD dOut dOut dX
          | 102 => .shlD dOut dOut rMid
          | 103 => .shrD dOut dOut rMid
          | 104 => .mulD dTmp dOne dOut
          | 105 => .shlD dTmp dTmp rMid
          | 106 => .shrD dTmp dTmp rMid
          | 107 => .subD dSh1 dSh1 dTmp
          | 108 => .shlD dSh1 dSh1 rMid
          | 109 => .shrD dSh1 dSh1 rMid
          | 110 => .mulD dTmp dAcc dSh1
          | 111 => .shlD dTmp dTmp rMid
          | 112 => .shrD dTmp dTmp rMid
          | 113 => .addD dTmp dTmp dTmp
          | 114 => .shlD dTmp dTmp rMid
          | 115 => .shrD dTmp dTmp rMid
          | 116 => .addD dTmp dTmp dCell
          | 117 => .shlD dTmp dTmp rMid
          | 118 => .shrD dTmp dTmp rMid
          | 119 => .mulD dOut dOne dTmp
          | 120 => .shlD dOut dOut rMid
          | 121 => .shrD dOut dOut rMid
          | 122 => .constD dTmp 2
          | 123 => .subD dTmp dTmp dOut
          | 124 => .shlD dTmp dTmp rMid
          | 125 => .shrD dTmp dTmp rMid
          | 126 => .mulD dOne dOne dTmp
          | 127 => .shlD dOne dOne rMid
          | _ => .faultI
    else
      if pc < 160 then
        match pc with
          | 128 => .shrD dOne dOne rMid
          | 129 => .subC rLo rLo rOne
          | 130 => .jump 85
          | 131 => .jump pcNewtonDispatch
          | 132 => .cmpLTC rCond rI rRowEnd
          | 133 => .jumpIfC rCond 137
          | 134 => .movC rLo rRowEnd
          | 135 => .movC rHi rI
          | 136 => .jump 140
          | 137 => .movC rLo rI
          | 138 => .movC rHi rRowEnd
          | 139 => .jump 140
          | 140 => .subC rDiff rHi rLo
          | 141 => .addC rTmp rN rN
          | 142 => .addC rTmp rTmp rOne
          | 143 => .subC rTmp2 rTmp rLo
          | 144 => .mulC rMid rLo rTmp2
          | 145 => .shrC rMid rMid rOne
          | 146 => .addC rAddr rMid rDiff
          | 147 => .loadD dCell rAddr
          | 148 => .shrD dCell dCell rE
          | 149 => .cmpEQC rCond rI rRowEnd
          | 150 => .jumpIfC rCond 152
          | 151 => .jump 156
          | 152 => .addD dCell dCell dCell
          | 153 => .shlD dCell dCell rE
          | 154 => .shrD dCell dCell rE
          | 155 => .jump 156
          | 156 => .constC rTmp2 1
          | 157 => .cmpLTC rCond rTmp2 rM
          | 158 => .jumpIfC rCond 160
          | 159 => .jump 162
          | _ => .faultI
      else
        match pc with
          | 160 => .shrD dCell dCell rOne
          | 161 => .jump 163
          | 162 => .constD dCell 0
          | 164 => .cmpLTC rCond rI rRowEnd
          | 165 => .jumpIfC rCond 169
          | 166 => .movC rLo rRowEnd
          | 167 => .movC rHi rI
          | 168 => .jump 172
          | 169 => .movC rLo rI
          | 170 => .movC rHi rRowEnd
          | 171 => .jump 172
          | 172 => .subC rDiff rHi rLo
          | 173 => .addC rTmp rN rN
          | 174 => .addC rTmp rTmp rOne
          | 175 => .subC rTmp2 rTmp rLo
          | 176 => .mulC rMid rLo rTmp2
          | 177 => .shrC rMid rMid rOne
          | 178 => .addC rAddr rMid rDiff
          | 179 => .loadD dCell rAddr
          | 180 => .shrD dCell dCell rE
          | 181 => .cmpEQC rCond rRowEnd rI
          | 182 => .jumpIfC rCond 190
          | 183 => .constC rTmp2 1
          | 184 => .cmpLTC rCond rTmp2 rM
          | 185 => .jumpIfC rCond 187
          | 186 => .jump 189
          | 187 => .shrD dCell dCell rOne
          | 188 => .jump 190
          | 189 => .constD dCell 0
          | 191 => .movC rW rI
          | _ => .faultI
  else
    if pc < 256 then
      if pc < 224 then
        match pc with
          | 192 => .cmpLTC rCond rI rRowEnd
          | 193 => .jumpIfC rCond 197
          | 194 => .movC rLo rRowEnd
          | 195 => .movC rHi rI
          | 196 => .jump 200
          | 197 => .movC rLo rI
          | 198 => .movC rHi rRowEnd
          | 199 => .jump 200
          | 200 => .subC rDiff rHi rLo
          | 201 => .addC rTmp rN rN
          | 202 => .addC rTmp rTmp rOne
          | 203 => .subC rTmp2 rTmp rLo
          | 204 => .mulC rMid rLo rTmp2
          | 205 => .shrC rMid rMid rOne
          | 206 => .addC rAddr rMid rDiff
          | 207 => .loadD dCell rAddr
          | 208 => .shrD dCell dCell rE
          | 209 => .movD dOut dCell
          | 210 => .movC rI rCursor
          | 211 => .cmpLTC rCond rI rRowEnd
          | 212 => .jumpIfC rCond 216
          | 213 => .movC rLo rRowEnd
          | 214 => .movC rHi rI
          | 215 => .jump 219
          | 216 => .movC rLo rI
          | 217 => .movC rHi rRowEnd
          | 218 => .jump 219
          | 219 => .subC rDiff rHi rLo
          | 220 => .addC rTmp rN rN
          | 221 => .addC rTmp rTmp rOne
          | 222 => .subC rTmp2 rTmp rLo
          | 223 => .mulC rMid rLo rTmp2
          | _ => .faultI
      else
        match pc with
          | 224 => .shrC rMid rMid rOne
          | 225 => .addC rAddr rMid rDiff
          | 226 => .loadD dCell rAddr
          | 227 => .shrD dCell dCell rE
          | 228 => .movD dTmp dCell
          | 229 => .cmpEQC rCond rRowEnd rCursor
          | 230 => .jumpIfC rCond 238
          | 231 => .constC rTmp2 1
          | 232 => .cmpLTC rCond rTmp2 rM
          | 233 => .jumpIfC rCond 235
          | 234 => .jump 237
          | 235 => .shrD dTmp dTmp rOne
          | 236 => .jump 238
          | 237 => .constD dTmp 0
          | 238 => .cmpEQC rCond rW rRowEnd
          | 239 => .jumpIfC rCond 303
          | 240 => .movC rI rCursor
          | 241 => .movC rRowEnd rW
          | 242 => .cmpLTC rCond rI rRowEnd
          | 243 => .jumpIfC rCond 247
          | 244 => .movC rLo rRowEnd
          | 245 => .movC rHi rI
          | 246 => .jump 250
          | 247 => .movC rLo rI
          | 248 => .movC rHi rRowEnd
          | 249 => .jump 250
          | 250 => .subC rDiff rHi rLo
          | 251 => .addC rTmp rN rN
          | 252 => .addC rTmp rTmp rOne
          | 253 => .subC rTmp2 rTmp rLo
          | 254 => .mulC rMid rLo rTmp2
          | 255 => .shrC rMid rMid rOne
          | _ => .faultI
    else
      if pc < 288 then
        match pc with
          | 256 => .addC rAddr rMid rDiff
          | 257 => .loadD dCell rAddr
          | 258 => .shrD dCell dCell rE
          | 259 => .movD dX dCell
          | 260 => .cmpEQC rCond rW rCursor
          | 261 => .jumpIfC rCond 269
          | 262 => .constC rTmp2 1
          | 263 => .cmpLTC rCond rTmp2 rM
          | 264 => .jumpIfC rCond 266
          | 265 => .jump 268
          | 266 => .shrD dX dX rOne
          | 267 => .jump 269
          | 268 => .constD dX 0
          | 269 => .movC rI rCursor
          | 270 => .movC rRowEnd rCursor
          | 271 => .cmpLTC rCond rI rRowEnd
          | 272 => .jumpIfC rCond 276
          | 273 => .movC rLo rRowEnd
          | 274 => .movC rHi rI
          | 275 => .jump 279
          | 276 => .movC rLo rI
          | 277 => .movC rHi rRowEnd
          | 278 => .jump 279
          | 279 => .subC rDiff rHi rLo
          | 280 => .addC rTmp rN rN
          | 281 => .addC rTmp rTmp rOne
          | 282 => .subC rTmp2 rTmp rLo
          | 283 => .mulC rMid rLo rTmp2
          | 284 => .shrC rMid rMid rOne
          | 285 => .addC rAddr rMid rDiff
          | 286 => .loadD dCell rAddr
          | 287 => .shrD dCell dCell rE
          | _ => .faultI
      else
        match pc with
          | 288 => .movD dAcc dCell
          | 289 => .mulD dCell dX dTmp
          | 290 => .shlD dCell dCell rE
          | 291 => .shrD dCell dCell rE
          | 292 => .addD dCell dCell dCell
          | 293 => .shlD dCell dCell rE
          | 294 => .shrD dCell dCell rE
          | 295 => .mulD dTmp dAcc dOut
          | 296 => .shlD dTmp dTmp rE
          | 297 => .shrD dTmp dTmp rE
          | 298 => .subD dCell dCell dTmp
          | 299 => .shlD dCell dCell rE
          | _ => .faultI

/-- Parameter instructions at labels 300 through 497. -/
def ramBody2Before498 (pc : ℕ) : Instr :=
  if pc < 384 then
    if pc < 320 then
      match pc with
        | 300 => .shrD dCell dCell rE
        | 301 => .movC rI rW
        | 302 => .jump 361
        | 303 => .movC rI rCursor
        | 304 => .movC rRowEnd rW
        | 305 => .cmpLTC rCond rI rRowEnd
        | 306 => .jumpIfC rCond 310
        | 307 => .movC rLo rRowEnd
        | 308 => .movC rHi rI
        | 309 => .jump 313
        | 310 => .movC rLo rI
        | 311 => .movC rHi rRowEnd
        | 312 => .jump 313
        | 313 => .subC rDiff rHi rLo
        | 314 => .addC rTmp rN rN
        | 315 => .addC rTmp rTmp rOne
        | 316 => .subC rTmp2 rTmp rLo
        | 317 => .mulC rMid rLo rTmp2
        | 318 => .shrC rMid rMid rOne
        | 319 => .addC rAddr rMid rDiff
        | _ => .faultI
    else
      if pc < 352 then
        match pc with
          | 320 => .loadD dCell rAddr
          | 321 => .shrD dCell dCell rE
          | 322 => .movD dX dCell
          | 323 => .cmpEQC rCond rW rCursor
          | 324 => .jumpIfC rCond 332
          | 325 => .constC rTmp2 1
          | 326 => .cmpLTC rCond rTmp2 rM
          | 327 => .jumpIfC rCond 329
          | 328 => .jump 331
          | 329 => .shrD dX dX rOne
          | 330 => .jump 332
          | 331 => .constD dX 0
          | 332 => .movC rI rCursor
          | 333 => .movC rRowEnd rCursor
          | 334 => .cmpLTC rCond rI rRowEnd
          | 335 => .jumpIfC rCond 339
          | 336 => .movC rLo rRowEnd
          | 337 => .movC rHi rI
          | 338 => .jump 342
          | 339 => .movC rLo rI
          | 340 => .movC rHi rRowEnd
          | 341 => .jump 342
          | 342 => .subC rDiff rHi rLo
          | 343 => .addC rTmp rN rN
          | 344 => .addC rTmp rTmp rOne
          | 345 => .subC rTmp2 rTmp rLo
          | 346 => .mulC rMid rLo rTmp2
          | 347 => .shrC rMid rMid rOne
          | 348 => .addC rAddr rMid rDiff
          | 349 => .loadD dCell rAddr
          | 350 => .shrD dCell dCell rE
          | 351 => .movD dAcc dCell
          | _ => .faultI
      else
        match pc with
          | 352 => .mulD dCell dX dX
          | 353 => .shlD dCell dCell rE
          | 354 => .shrD dCell dCell rE
          | 355 => .mulD dTmp dAcc dOut
          | 356 => .shlD dTmp dTmp rE
          | 357 => .shrD dTmp dTmp rE
          | 358 => .subD dCell dCell dTmp
          | 359 => .shlD dCell dCell rE
          | 360 => .shrD dCell dCell rE
          | 361 => .movC rI rW
          | 362 => .addC rW rE rM
          | 363 => .jump 482
          | 364 => .constC rTmp2 0
          | 365 => .cmpEQC rCond rDiff rTmp2
          | 366 => .jumpIfC rCond 372
          | 367 => .constC rTmp2 1
          | 368 => .cmpEQC rCond rDiff rTmp2
          | 369 => .jumpIfC rCond 373
          | 370 => .jump 374
          | 372 => .jump 710
          | 373 => .jump 572
          | 374 => .jump 720
          | 375 => .constC rI 0
          | 376 => .constC rRowEnd 0
          | 377 => .cmpLTC rCond rI rN
          | 378 => .jumpIfC rCond 380
          | 379 => .jump 427
          | 380 => .movC rRowEnd rI
          | 381 => .cmpLTC rCond rRowEnd rN
          | 382 => .jumpIfC rCond 384
          | 383 => .jump 410
          | _ => .faultI
  else
    if pc < 448 then
      if pc < 416 then
        match pc with
          | 384 => .cmpEQC rCond rI rRowEnd
          | 385 => .jumpIfC rCond 408
          | 386 => .cmpLTC rCond rI rRowEnd
          | 387 => .jumpIfC rCond 391
          | 388 => .movC rLo rRowEnd
          | 389 => .movC rHi rI
          | 390 => .jump 394
          | 391 => .movC rLo rI
          | 392 => .movC rHi rRowEnd
          | 393 => .jump 394
          | 394 => .subC rDiff rHi rLo
          | 395 => .addC rTmp rN rN
          | 396 => .addC rTmp rTmp rOne
          | 397 => .subC rTmp2 rTmp rLo
          | 398 => .mulC rMid rLo rTmp2
          | 399 => .shrC rMid rMid rOne
          | 400 => .addC rAddr rMid rDiff
          | 401 => .loadD dCell rAddr
          | 402 => .shrD dCell dCell rE
          | 403 => .constD dTmp 1
          | 404 => .andD dTmp dCell dTmp
          | 405 => .eqD rCond dTmp dZero
          | 406 => .jumpIfC rCond 408
          | 407 => .jump 412
          | 408 => .addC rRowEnd rRowEnd rOne
          | 409 => .jump 381
          | 410 => .addC rI rI rOne
          | 411 => .jump 377
          | 412 => .subD dTmp dZero dCell
          | 413 => .shlD dTmp dTmp rE
          | 414 => .shrD dTmp dTmp rE
          | 415 => .movD dOut dTmp
          | _ => .faultI
      else
        match pc with
          | 416 => .movC rCursor rRowEnd
          | 417 => .movC rRowEnd rI
          | 418 => .jump 440
          | 419 => .constD dAcc 0
          | 420 => .constD dX 1
          | 421 => .subD dX dZero dX
          | 422 => .shlD dX dX rE
          | 423 => .shrD dX dX rE
          | 424 => .constC rDiff 1
          | 425 => .movC rMid rE
          | 426 => .jump 71
          | 427 => .constC rI 0
          | 428 => .jump 430
          | 430 => .cmpLTC rCond rI rN
          | 431 => .jumpIfC rCond 433
          | 432 => .jump 498
          | 433 => .movC rRowEnd rI
          | 434 => .jump 463
          | 440 => .movC rLo rI
          | 441 => .movC rHi rI
          | 442 => .subC rDiff rHi rLo
          | 443 => .addC rTmp rN rN
          | 444 => .addC rTmp rTmp rOne
          | 445 => .subC rTmp2 rTmp rLo
          | 446 => .mulC rMid rLo rTmp2
          | 447 => .shrC rMid rMid rOne
          | _ => .faultI
    else
      if pc < 480 then
        match pc with
          | 448 => .addC rAddr rMid rDiff
          | 449 => .loadD dCell rAddr
          | 450 => .shrD dCell dCell rE
          | 451 => .cmpEQC rCond rI rCursor
          | 452 => .jumpIfC rCond 458
          | 453 => .movD dAcc dCell
          | 454 => .movC rI rCursor
          | 455 => .jump 440
          | 456 => .jump 440
          | 458 => .movD dX dCell
          | 459 => .movD dCell dOut
          | 460 => .constC rDiff 0
          | 461 => .movC rMid rE
          | 462 => .jump 71
          | 463 => .movC rLo rI
          | 464 => .movC rHi rI
          | 465 => .subC rDiff rHi rLo
          | 466 => .addC rTmp rN rN
          | 467 => .addC rTmp rTmp rOne
          | 468 => .subC rTmp2 rTmp rLo
          | 469 => .mulC rMid rLo rTmp2
          | 470 => .shrC rMid rMid rOne
          | 471 => .addC rAddr rMid rDiff
          | 472 => .loadD dCell rAddr
          | 473 => .shrD dCell dCell rE
          | 474 => .constD dTmp 1
          | 475 => .andD dTmp dCell dTmp
          | 476 => .eqD rCond dTmp dZero
          | 477 => .jumpIfC rCond 479
          | 478 => .jump 419
          | 479 => .addC rI rI rOne
          | _ => .faultI
      else
        match pc with
          | 480 => .jump 430
          | 482 => .constD dTmp 0
          | 483 => .eqD rCond dZero dTmp
          | 484 => .jumpIfC rCond 486
          | 485 => .jump 585
          | 486 => .orD dSh1 dCell
          | 487 => .addC rI rI rOne
          | 488 => .cmpLTC rCond rI rN
          | 489 => .jumpIfC rCond 580
          | 490 => .jump 582
          | _ => .faultI

/-- Parameter instructions from label 498 onward. -/
def ramBody2From498 (pc : ℕ) : Instr :=
  if pc < 576 then
    if pc < 512 then
      match pc with
        | 498 => .haltA
        | 500 => .eqD rCond dAcc dZero
        | 501 => .jumpIfC rCond 520
        | 502 => .constC rLo 0
        | 503 => .movC rHi rW
        | 504 => .movD dX dAcc
        | 505 => .subC rDiff rHi rLo
        | 506 => .cmpLTC rCond rOne rDiff
        | 507 => .jumpIfC rCond 510
        | 508 => .movC rE rLo
        | 509 => .jump 522
        | 510 => .shrC rTmp rDiff rOne
        | 511 => .addC rMid rLo rTmp
        | _ => .faultI
    else
      if pc < 544 then
        match pc with
          | 512 => .shrD dSh1 dX rMid
          | 513 => .shlD dSh1 dSh1 rMid
          | 514 => .eqD rCond dSh1 dX
          | 515 => .jumpIfC rCond 518
          | 516 => .movC rHi rMid
          | 517 => .jump 505
          | 518 => .movC rLo rMid
          | 519 => .jump 505
          | 520 => .movC rE rW
          | 521 => .jump 522
          | 522 => .movC rRowEnd rE
          | 523 => .cmpLTC rCond rM rRowEnd
          | 524 => .jumpIfC rCond 527
          | 525 => .jump 528
          | 527 => .movC rRowEnd rM
          | 528 => .subC rE rW rM
          | 529 => .cmpLTC rCond rAddr rOne
          | 530 => .jumpIfC rCond 532
          | 531 => .jump 662
          | 532 => .movC rI rCursor
          | 533 => .jump 534
          | 534 => .cmpEQC rCond rRowEnd rM
          | 535 => .jumpIfC rCond 542
          | 536 => .movC rTmp rRowEnd
          | 537 => .shrC rTmp rTmp rOne
          | 538 => .addC rTmp rTmp rTmp
          | 539 => .cmpEQC rCond rTmp rRowEnd
          | 540 => .jumpIfC rCond 545
          | 541 => .jump 498
          | 542 => .movD dAcc dOne
          | 543 => .constC rDiff 1
          | _ => .faultI
      else
        match pc with
          | 544 => .jump 496
          | 545 => .constD dTmp 1
          | 546 => .shlD dTmp dTmp rRowEnd
          | 547 => .movD dSh1 dTmp
          | 548 => .constD dZero 1
          | 549 => .constC rI 0
          | 550 => .jump 596
          | 571 => .jump 496
          | 572 => .jump 574
          | 573 => .jump 496
          | 574 => .constD dZero 0
          | 575 => .movD dOne dSh1
          | _ => .faultI
  else
    if pc < 672 then
      if pc < 640 then
        match pc with
          | 576 => .movC rCursor rI
          | 577 => .constC rI 0
          | 578 => .constD dSh1 0
          | 579 => .jump 488
          | 580 => .movC rRowEnd rI
          | 581 => .jump 191
          | 582 => .movD dAcc dSh1
          | 583 => .constC rAddr 0
          | 584 => .jump 500
          | 585 => .constD dTmp 1
          | 586 => .subD dTmp dSh1 dTmp
          | 587 => .andD dTmp dCell dTmp
          | 588 => .constD dAcc 0
          | 589 => .eqD rCond dTmp dAcc
          | 590 => .jumpIfC rCond 592
          | 591 => .jump 601
          | 592 => .andD dTmp dCell dSh1
          | 593 => .eqD rCond dTmp dAcc
          | 594 => .jumpIfC rCond 601
          | 595 => .jump 603
          | 596 => .cmpLTC rCond rI rN
          | 597 => .jumpIfC rCond 599
          | 598 => .jump 498
          | 599 => .movC rRowEnd rI
          | 600 => .jump 191
          | 601 => .addC rI rI rOne
          | 602 => .jump 596
          | 603 => .constC rAddr 1
          | 604 => .movD dAcc dSh1
          | 605 => .jump 606
          | 606 => .constD dZero 0
          | 607 => .jump 500
          | _ => .faultI
      else
        match pc with
          | 662 => .constD dZero 0
          | 663 => .subC rM rM rRowEnd
          | 664 => .constC rTmp2 3
          | 665 => .cmpLTC rCond rM rTmp2
          | 666 => .jumpIfC rCond 694
          | 667 => .constC rTmp2 3
          | 668 => .cmpEQC rCond rM rTmp2
          | 669 => .jumpIfC rCond 678
          | 670 => .shrD dCell dCell rRowEnd
          | 671 => .shrD dTmp dCell rTmp2
          | _ => .faultI
    else
      if pc < 704 then
        match pc with
          | 672 => .shlD dTmp dTmp rOne
          | 673 => .jump 680
          | 678 => .shrD dCell dCell rRowEnd
          | 679 => .constD dTmp 0
          | 680 => .movD dX dTmp
          | 681 => .subD dX dZero dX
          | 682 => .subC rAddr rW rM
          | 683 => .shlD dX dX rAddr
          | 684 => .shrD dX dX rAddr
          | 685 => .movD dZero dOne
          | 686 => .constD dAcc 1
          | 687 => .constD dCell 1
          | 688 => .movC rMid rAddr
          | 689 => .constC rDiff 2
          | 690 => .jump 691
          | 691 => .movC rRowEnd rI
          | 692 => .movC rI rCursor
          | 693 => .jump 71
          | 694 => .movD dAcc dOne
          | 695 => .constD dOne 1
          | 696 => .constC rDiff 2
          | 697 => .movC rRowEnd rI
          | 698 => .movC rI rCursor
          | 699 => .subC rTmp rW rE
          | 700 => .subC rTmp rTmp rM
          | 701 => .shrC rLo rTmp rOne
          | 702 => .subC rM rW rE
          | 703 => .jump 496
          | _ => .faultI
      else
        match pc with
          | 710 => .movC rTmp rRowEnd
          | 711 => .movC rRowEnd rI
          | 712 => .movC rI rTmp
          | 713 => .constD dZero 0
          | 714 => .jump 496
          | 720 => .movC rRowEnd rRowEnd
          | 721 => .subC rTmp rW rE
          | 722 => .subC rTmp rTmp rM
          | 723 => .shrC rLo rTmp rOne
          | 724 => .subC rM rW rE
          | 725 => .movD dAcc dZero
          | 726 => .constD dZero 0
          | 727 => .constC rDiff 2
          | 728 => .movC rI rI
          | 729 => .jump 496
          | _ => .faultI

/-- Parameter fetch dispatch. Unassigned labels fetch `faultI`; the table
segmentation is definitionally transparent and preserves every label. -/
def ramBody2 (pc : ℕ) : Instr :=
  if pc < 300 then ramBody2Before300 pc
  else if pc < 498 then ramBody2Before498 pc
  else ramBody2From498 pc

/-- The combined content and parameter program. -/
def ramInstrAt2 (pc : ℕ) : Instr :=
  if pc < ramProgLen then ramInstrAt pc else ramBody2 pc

theorem ramInstrAt2_of_lt {pc : ℕ} (h : pc < ramProgLen) :
    ramInstrAt2 pc = ramInstrAt pc := by
  simp [ramInstrAt2, h]

theorem ramInstrAt2_of_ge {pc : ℕ} (h : ramProgLen ≤ pc) :
    ramInstrAt2 pc = ramBody2 pc := by
  simp [ramInstrAt2, show ¬pc < ramProgLen by omega]

set_option maxRecDepth 4096 in
/-- Every jump target of the combined program (below `progLen2`) is itself
below `progLen2`: a decidable check over the finite program. -/
theorem ramInstrAt2_jumpTarget_lt :
    ∀ pc, pc < progLen2 →
      (match ramInstrAt2 pc with
      | .jump t => t
      | .jumpIfC _ t => t
      | _ => 0) < progLen2 := by
  decide

set_option maxRecDepth 4096 in
/-- The last label is a non-advancing fault instruction. -/
theorem ramInstrAt2_last : ramInstrAt2 (progLen2 - 1) = .faultI := by
  rw [ramInstrAt2_of_ge (by decide)]
  rfl

/-- Every step of the combined program keeps the program counter within
`progLen2`. -/
theorem ramStepAt2_pc_lt {n w : ℕ} {s : RamState n w}
    (hpc : s.pc < progLen2) :
    (stepAt ramInstrAt2 s).pc < progLen2 := by
  by_cases hrun : s.st = RamStatus.running
  · unfold stepAt
    rw [ite_eq_left hrun]
    by_cases hlast : s.pc = progLen2 - 1
    · rw [hlast, ramInstrAt2_last]
      show (ramFaultedState s).pc < progLen2
      exact hpc
    · have hpc' : s.pc + 1 < progLen2 := by omega
      cases hh : ramInstrAt2 s.pc with
      | jump t =>
          have h1 := ramInstrAt2_jumpTarget_lt s.pc hpc
          rw [hh] at h1
          exact h1
      | jumpIfC c t =>
          have h1 := ramInstrAt2_jumpTarget_lt s.pc hpc
          rw [hh] at h1
          simp only []
          split_ifs
          · exact h1
          · rw [ramNextPc_pc]
            exact hpc'
      | _ =>
          dsimp only
          (try split_ifs) <;> first
            | exact hpc
            | (show s.pc + 1 < progLen2; exact hpc')
  · rw [stepAt_of_not_running hrun]
    exact hpc

theorem ramRunStepsAt2_pc_lt {n w : ℕ} {s : RamState n w}
    (hpc : s.pc < progLen2) (k : ℕ) :
    (runStepsAt ramInstrAt2 k s).pc < progLen2 := by
  induction k generalizing s with
  | zero => exact hpc
  | succ k ih =>
      rw [runStepsAt_succ]
      exact ih (ramStepAt2_pc_lt hpc)

/-- The joint PC/status word of the combined program stays within the
control bound: `pc < 760` gives `pc * 4 + statusCode ≤ 3043 < 4096`. -/
theorem ramControlWord2_lt_ctrlBound {n w : ℕ} {s : RamState n w}
    (hpc : s.pc < progLen2) :
    ramControlWord s < ctrlBound n w := by
  have h4096 := le_4096_ctrlBound n w
  have hsc := statusCode_le s.st
  unfold ramControlWord progLen2 at *
  omega

/-- Linked fetch: the content active halt becomes a jump to parameter entry. -/
def linkedInstrAt2 (pc : ℕ) : Instr :=
  if pc = pcActiveHalt then .jump pcDEntry else ramInstrAt2 pc

theorem linkedInstrAt2_activeHalt :
    linkedInstrAt2 pcActiveHalt = .jump pcDEntry := by
  simp [linkedInstrAt2]

theorem linkedInstrAt2_of_ne {pc : ℕ} (h : pc ≠ pcActiveHalt) :
    linkedInstrAt2 pc = ramInstrAt2 pc := by
  simp [linkedInstrAt2, h]

end Dyadic.RankOne
