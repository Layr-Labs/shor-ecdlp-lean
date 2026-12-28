import ShorECDLP.Submission.Entrant.SkyMathR10

set_option Elab.async false

namespace ShorECDLP.Entrant.SkywalkTail485
noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

/-! ## Round-2 Concrete `S = 439, m = 216, tNum = 1950` Global V2 Certificate -/

def pw440R10 (i : Nat) : Nat :=
  if 439 ≤ i then 2 else
  (if i < 254 then (if i < 126 then (if i < 76 then (if i < 50 then (if i < 38 then (if i < 30 then (if i < 28 then (if i < 25 then 258 else 257) else (if i < 29 then 256 else 255)) else (if i < 34 then (if i < 33 then 254 else 253) else (if i < 35 then 252 else 251))) else (if i < 44 then (if i < 40 then (if i < 39 then 250 else 249) else (if i < 43 then 248 else 247)) else (if i < 48 then (if i < 45 then 246 else 245) else (if i < 49 then 244 else 243)))) else (if i < 64 then (if i < 57 then (if i < 54 then (if i < 53 then 242 else 241) else (if i < 55 then 240 else 239)) else (if i < 60 then (if i < 59 then 238 else 237) else (if i < 62 then 236 else 235))) else (if i < 70 then (if i < 67 then (if i < 65 then 234 else 233) else (if i < 68 then 232 else 231)) else (if i < 73 then (if i < 71 then 230 else 229) else (if i < 74 then 228 else 227))))) else (if i < 101 then (if i < 88 then (if i < 82 then (if i < 79 then (if i < 78 then 226 else 225) else (if i < 81 then 224 else 223)) else (if i < 85 then (if i < 84 then 222 else 221) else (if i < 87 then 220 else 219))) else (if i < 95 then (if i < 92 then (if i < 90 then 218 else 217) else (if i < 93 then 216 else 215)) else (if i < 98 then (if i < 96 then 214 else 213) else (if i < 99 then 212 else 211)))) else (if i < 113 then (if i < 107 then (if i < 104 then (if i < 102 then 210 else 209) else (if i < 106 then 208 else 207)) else (if i < 110 then (if i < 109 then 206 else 205) else (if i < 112 then 204 else 203))) else (if i < 119 then (if i < 116 then (if i < 115 then 202 else 201) else (if i < 118 then 200 else 199)) else (if i < 123 then (if i < 121 then 198 else 197) else (if i < 124 then 196 else 195)))))) else (if i < 175 then (if i < 150 then (if i < 138 then (if i < 132 then (if i < 129 then (if i < 127 then 194 else 193) else (if i < 130 then 192 else 191)) else (if i < 135 then (if i < 133 then 190 else 189) else (if i < 136 then 188 else 187))) else (if i < 144 then (if i < 141 then (if i < 139 then 186 else 185) else (if i < 143 then 184 else 183)) else (if i < 147 then (if i < 146 then 182 else 181) else (if i < 149 then 180 else 179)))) else (if i < 163 then (if i < 156 then (if i < 153 then (if i < 152 then 178 else 177) else (if i < 155 then 176 else 175)) else (if i < 160 then (if i < 158 then 174 else 173) else (if i < 161 then 172 else 171))) else (if i < 169 then (if i < 166 then (if i < 164 then 170 else 169) else (if i < 167 then 168 else 167)) else (if i < 172 then (if i < 170 then 166 else 165) else (if i < 173 then 164 else 163))))) else (if i < 200 then (if i < 187 then (if i < 181 then (if i < 178 then (if i < 176 then 162 else 161) else (if i < 180 then 160 else 159)) else (if i < 184 then (if i < 183 then 158 else 157) else (if i < 186 then 156 else 155))) else (if i < 193 then (if i < 190 then (if i < 189 then 154 else 153) else (if i < 192 then 152 else 151)) else (if i < 197 then (if i < 195 then 150 else 149) else (if i < 198 then 148 else 147)))) else (if i < 246 then (if i < 205 then (if i < 203 then (if i < 201 then 146 else 145) else (if i < 204 then 144 else 143)) else (if i < 209 then (if i < 208 then 142 else 141) else (if i < 245 then 140 else 139))) else (if i < 250 then (if i < 248 then (if i < 247 then 138 else 137) else (if i < 249 then 136 else 135)) else (if i < 252 then (if i < 251 then 134 else 133) else (if i < 253 then 132 else 131))))))) else (if i < 352 then (if i < 300 then (if i < 273 then (if i < 262 then (if i < 258 then (if i < 256 then (if i < 255 then 130 else 129) else (if i < 257 then 128 else 127)) else (if i < 260 then (if i < 259 then 126 else 125) else (if i < 261 then 124 else 123))) else (if i < 266 then (if i < 264 then (if i < 263 then 122 else 121) else (if i < 265 then 120 else 119)) else (if i < 270 then (if i < 269 then 118 else 117) else (if i < 272 then 116 else 115)))) else (if i < 287 then (if i < 280 then (if i < 277 then (if i < 276 then 114 else 113) else (if i < 279 then 112 else 111)) else (if i < 284 then (if i < 282 then 110 else 109) else (if i < 285 then 108 else 107))) else (if i < 294 then (if i < 290 then (if i < 289 then 106 else 105) else (if i < 292 then 104 else 103)) else (if i < 297 then (if i < 295 then 102 else 101) else (if i < 298 then 100 else 99))))) else (if i < 326 then (if i < 313 then (if i < 307 then (if i < 303 then (if i < 302 then 98 else 97) else (if i < 305 then 96 else 95)) else (if i < 310 then (if i < 308 then 94 else 93) else (if i < 312 then 92 else 91))) else (if i < 320 then (if i < 316 then (if i < 315 then 90 else 89) else (if i < 318 then 88 else 87)) else (if i < 323 then (if i < 321 then 86 else 85) else (if i < 325 then 84 else 83)))) else (if i < 339 then (if i < 333 then (if i < 330 then (if i < 328 then 82 else 81) else (if i < 331 then 80 else 79)) else (if i < 336 then (if i < 334 then 78 else 77) else (if i < 338 then 76 else 75))) else (if i < 346 then (if i < 343 then (if i < 341 then 74 else 73) else (if i < 344 then 72 else 71)) else (if i < 349 then (if i < 348 then 70 else 69) else (if i < 351 then 68 else 67)))))) else (if i < 406 then (if i < 379 then (if i < 365 then (if i < 359 then (if i < 356 then (if i < 354 then 66 else 65) else (if i < 357 then 64 else 63)) else (if i < 362 then (if i < 361 then 62 else 61) else (if i < 364 then 60 else 59))) else (if i < 372 then (if i < 369 then (if i < 367 then 58 else 57) else (if i < 370 then 56 else 55)) else (if i < 375 then (if i < 374 then 54 else 53) else (if i < 377 then 52 else 51)))) else (if i < 391 then (if i < 385 then (if i < 382 then (if i < 380 then 50 else 49) else (if i < 383 then 48 else 47)) else (if i < 388 then (if i < 387 then 46 else 45) else (if i < 390 then 44 else 43))) else (if i < 399 then (if i < 395 then (if i < 394 then 42 else 41) else (if i < 396 then 40 else 39)) else (if i < 401 then (if i < 400 then 38 else 37) else (if i < 405 then 36 else 35))))) else (if i < 422 then (if i < 414 then (if i < 410 then (if i < 408 then (if i < 407 then 34 else 33) else (if i < 409 then 32 else 31)) else (if i < 412 then (if i < 411 then 30 else 29) else (if i < 413 then 28 else 27))) else (if i < 418 then (if i < 416 then (if i < 415 then 26 else 25) else (if i < 417 then 24 else 23)) else (if i < 420 then (if i < 419 then 22 else 21) else (if i < 421 then 20 else 19)))) else (if i < 430 then (if i < 426 then (if i < 424 then (if i < 423 then 18 else 17) else (if i < 425 then 16 else 15)) else (if i < 428 then (if i < 427 then 14 else 13) else (if i < 429 then 12 else 11))) else (if i < 434 then (if i < 432 then (if i < 431 then 10 else 9) else (if i < 433 then 8 else 7)) else (if i < 436 then (if i < 435 then 6 else 5) else (if i < 437 then 4 else (if i < 438 then 3 else 2)))))))))

def kBoundV2 (k : Nat) : Nat :=
  if 402 ≤ k then 1000 else
  (if k < 194 then (if k < 114 then (if k < 75 then (if k < 56 then (if k < 36 then (if k < 26 then 282 else (if k < 31 then 284 else 286)) else (if k < 46 then (if k < 41 then 288 else 290) else (if k < 51 then 292 else 294))) else (if k < 63 then (if k < 58 then 295 else (if k < 61 then 296 else 297)) else (if k < 69 then (if k < 66 then 298 else 299) else (if k < 72 then 300 else 301)))) else (if k < 94 then (if k < 83 then (if k < 77 then 302 else (if k < 80 then 303 else 304)) else (if k < 89 then (if k < 86 then 305 else 306) else (if k < 91 then 307 else 308))) else (if k < 103 then (if k < 97 then 309 else (if k < 100 then 310 else 311)) else (if k < 108 then (if k < 105 then 312 else 313) else (if k < 111 then 314 else 315))))) else (if k < 154 then (if k < 134 then (if k < 122 then (if k < 117 then 316 else (if k < 120 then 317 else 318)) else (if k < 128 then (if k < 125 then 319 else 320) else (if k < 131 then 321 else 322))) else (if k < 142 then (if k < 137 then 323 else (if k < 140 then 324 else 325)) else (if k < 148 then (if k < 145 then 326 else 327) else (if k < 151 then 328 else 329)))) else (if k < 174 then (if k < 162 then (if k < 157 then 330 else (if k < 159 then 331 else 332)) else (if k < 168 then (if k < 165 then 333 else 334) else (if k < 171 then 335 else 336))) else (if k < 182 then (if k < 177 then 337 else (if k < 179 then 338 else 339)) else (if k < 188 then (if k < 185 then 340 else 341) else (if k < 191 then 342 else 343)))))) else (if k < 327 then (if k < 291 then (if k < 271 then (if k < 202 then (if k < 196 then 344 else (if k < 199 then 345 else 346)) else (if k < 210 then (if k < 206 then 347 else 349) else (if k < 267 then 384 else 386))) else (if k < 281 then (if k < 274 then 387 else (if k < 278 then 389 else 390)) else (if k < 286 then (if k < 283 then 391 else 392) else (if k < 288 then 393 else 394)))) else (if k < 309 then (if k < 299 then (if k < 293 then 395 else (if k < 296 then 396 else 397)) else (if k < 304 then (if k < 301 then 398 else 399) else (if k < 306 then 400 else 401))) else (if k < 317 then (if k < 311 then 402 else (if k < 314 then 403 else 404)) else (if k < 322 then (if k < 319 then 405 else 406) else (if k < 324 then 407 else 408))))) else (if k < 363 then (if k < 345 then (if k < 335 then (if k < 329 then 409 else (if k < 332 then 410 else 411)) else (if k < 340 then (if k < 337 then 412 else 413) else (if k < 342 then 414 else 415))) else (if k < 353 then (if k < 347 then 416 else (if k < 350 then 417 else 418)) else (if k < 358 then (if k < 355 then 419 else 420) else (if k < 360 then 421 else 422)))) else (if k < 381 then (if k < 371 then (if k < 366 then 423 else (if k < 368 then 424 else 425)) else (if k < 376 then (if k < 373 then 426 else 427) else (if k < 378 then 428 else 429))) else (if k < 389 then (if k < 384 then 430 else (if k < 386 then 431 else 432)) else (if k < 397 then (if k < 392 then 433 else 435) else (if k < 402 then 437 else 1000)))))))

theorem kBoundV2_ok : checkSufBound 439 pw440R10 kBoundV2 = true := by
  decide +kernel

def d_invT0_V2 : DyadicHi := ⟨2563879190, 305⟩

theorem d_invT0_V2_eq : ((DyadicHi.ofRat 1000 1950).pow 7).shift (7 * (49 : Int)) = d_invT0_V2 := by
  decide +kernel

def slicesAJ0_V2 : List (Nat × Nat × DyadicHi) := [
  (0, 30, ⟨2605498476, -54⟩),
  (30, 60, ⟨3735972149, -54⟩),
  (60, 90, ⟨3704849577, -55⟩),
  (90, 120, ⟨3773249153, -55⟩),
  (120, 150, ⟨3644868730, -55⟩),
  (150, 180, ⟨3811654676, -55⟩),
  (180, 210, ⟨2410945956, -53⟩),
  (210, 240, ⟨0, 0⟩),
  (240, 270, ⟨2986344461, -153⟩),
  (270, 300, ⟨2639265809, -158⟩),
  (300, 330, ⟨2873622545, -170⟩),
  (330, 360, ⟨3938975763, -182⟩),
  (360, 390, ⟨3938451474, -194⟩),
  (390, 420, ⟨2318011253, -78⟩),
  (420, 439, ⟨0, 0⟩)
]

def slicesBC_V2 : List (Nat × Nat × DyadicHi) := [
  (218, 255, ⟨0, 0⟩),
  (255, 259, ⟨2945951807, -65⟩),
  (259, 263, ⟨3436075808, -61⟩),
  (263, 267, ⟨4004652909, -58⟩),
  (267, 271, ⟨2891473842, -58⟩),
  (271, 275, ⟨3781789882, -58⟩),
  (275, 279, ⟨2955099513, -58⟩),
  (279, 283, ⟨3791590638, -58⟩),
  (283, 287, ⟨3714734987, -58⟩),
  (287, 291, ⟨3471579573, -58⟩),
  (291, 295, ⟨3345097428, -58⟩),
  (295, 299, ⟨4080271896, -58⟩),
  (299, 303, ⟨3892365932, -58⟩),
  (303, 307, ⟨3524038331, -58⟩),
  (307, 311, ⟨3796427824, -58⟩),
  (311, 315, ⟨3580459425, -58⟩),
  (315, 319, ⟨2161441138, -57⟩),
  (319, 323, ⟨4062909118, -58⟩),
  (323, 327, ⟨3693741848, -58⟩),
  (327, 331, ⟨3459994578, -58⟩),
  (331, 335, ⟨4160248975, -58⟩),
  (335, 339, ⟨3894599389, -58⟩),
  (339, 343, ⟨3490057449, -58⟩),
  (343, 347, ⟨3723159300, -58⟩),
  (347, 351, ⟨3469002755, -58⟩),
  (351, 355, ⟨4165699151, -58⟩),
  (355, 359, ⟨3878450818, -58⟩),
  (359, 363, ⟨3509793361, -58⟩),
  (363, 367, ⟨2165843371, -57⟩),
  (367, 371, ⟨3910632772, -58⟩),
  (371, 375, ⟨3658770243, -58⟩),
  (375, 379, ⟨3271986515, -58⟩),
  (379, 383, ⟨4062498300, -58⟩),
  (383, 387, ⟨3649898612, -58⟩),
  (387, 391, ⟨2270658818, -57⟩),
  (391, 395, ⟨3044394823, -58⟩),
  (395, 399, ⟨3717568765, -58⟩),
  (399, 402, ⟨2262015134, -57⟩),
  (402, 439, ⟨0, 0⟩)
]

def slicesR2_V2 : List (Nat × Nat × DyadicHi) := [
  (1, 100, ⟨0, 0⟩),
  (100, 180, ⟨3623878656, -73⟩),
  (180, 215, ⟨2348810240, -73⟩),
  (215, 228, ⟨3599607416, -67⟩),
  (228, 229, ⟨3428961150, -68⟩),
  (229, 230, ⟨2179458534, -66⟩),
  (230, 231, ⟨2810302280, -65⟩),
  (231, 232, ⟨3645431189, -64⟩),
  (232, 233, ⟨2293976345, -62⟩),
  (233, 234, ⟨2763700035, -61⟩),
  (234, 235, ⟨2989870448, -60⟩),
  (235, 236, ⟨2517677429, -59⟩),
  (236, 237, ⟨2921198161, -59⟩),
  (237, 238, ⟨3305039152, -59⟩),
  (238, 239, ⟨3758067536, -59⟩),
  (239, 240, ⟨2153433616, -58⟩),
  (240, 241, ⟨2443425646, -58⟩),
  (241, 242, ⟨2795537608, -58⟩),
  (242, 243, ⟨3159999007, -58⟩),
  (243, 244, ⟨3559099700, -58⟩),
  (244, 245, ⟨3971356167, -58⟩),
  (245, 246, ⟨4266182138, -58⟩),
  (246, 247, ⟨2249899754, -57⟩),
  (247, 248, ⟨4143652651, -58⟩),
  (248, 249, ⟨3450197439, -58⟩),
  (249, 250, ⟨2730967232, -58⟩),
  (250, 251, ⟨3996482814, -59⟩),
  (251, 252, ⟨3053409267, -59⟩),
  (252, 253, ⟨2303126958, -59⟩),
  (253, 254, ⟨3732680452, -60⟩),
  (254, 255, ⟨2677582900, -60⟩),
  (255, 256, ⟨3296652480, -61⟩),
  (256, 257, ⟨3823107161, -62⟩),
  (257, 258, ⟨3823107161, -63⟩),
  (258, 259, ⟨3823107161, -64⟩),
  (259, 260, ⟨3823107161, -65⟩),
  (260, 261, ⟨3823107161, -66⟩),
  (261, 262, ⟨3823107161, -67⟩),
  (262, 310, ⟨3812409756, -67⟩),
  (310, 370, ⟨2394498659, -115⟩),
  (370, 438, ⟨2222887675, -176⟩)
]

private theorem sl_aj0_0 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 0 30 = ⟨2605498476, -54⟩ := by decide +kernel
private theorem sl_aj0_1 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 30 30 = ⟨3735972149, -54⟩ := by decide +kernel
private theorem sl_aj0_2 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 60 30 = ⟨3704849577, -55⟩ := by decide +kernel
private theorem sl_aj0_3 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 90 30 = ⟨3773249153, -55⟩ := by decide +kernel
private theorem sl_aj0_4 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 120 30 = ⟨3644868730, -55⟩ := by decide +kernel
private theorem sl_aj0_5 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 150 30 = ⟨3811654676, -55⟩ := by decide +kernel
private theorem sl_aj0_6 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 180 30 = ⟨2410945956, -53⟩ := by decide +kernel
private theorem sl_aj0_7 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 210 30 = ⟨0, 0⟩ := by decide +kernel
private theorem sl_aj0_8 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 240 30 = ⟨2986344461, -153⟩ := by decide +kernel
private theorem sl_aj0_9 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 270 30 = ⟨2639265809, -158⟩ := by decide +kernel
private theorem sl_aj0_10 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 300 30 = ⟨2873622545, -170⟩ := by decide +kernel
private theorem sl_aj0_11 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 330 30 = ⟨3938975763, -182⟩ := by decide +kernel
private theorem sl_aj0_12 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 360 30 = ⟨3938451474, -194⟩ := by decide +kernel
private theorem sl_aj0_13 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 390 30 = ⟨2318011253, -78⟩ := by decide +kernel
private theorem sl_aj0_14 : evalDropAJ0SliceV2 439 216 pw440R10 d_invT0_V2 420 19 = ⟨0, 0⟩ := by decide +kernel

private theorem sl_bc_0 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 218 37 = ⟨0, 0⟩ := by decide +kernel
private theorem sl_bc_1 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 255 4 = ⟨2945951807, -65⟩ := by decide +kernel
private theorem sl_bc_2 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 259 4 = ⟨3436075808, -61⟩ := by decide +kernel
private theorem sl_bc_3 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 263 4 = ⟨4004652909, -58⟩ := by decide +kernel
private theorem sl_bc_4 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 267 4 = ⟨2891473842, -58⟩ := by decide +kernel
private theorem sl_bc_5 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 271 4 = ⟨3781789882, -58⟩ := by decide +kernel
private theorem sl_bc_6 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 275 4 = ⟨2955099513, -58⟩ := by decide +kernel
private theorem sl_bc_7 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 279 4 = ⟨3791590638, -58⟩ := by decide +kernel
private theorem sl_bc_8 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 283 4 = ⟨3714734987, -58⟩ := by decide +kernel
private theorem sl_bc_9 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 287 4 = ⟨3471579573, -58⟩ := by decide +kernel
private theorem sl_bc_10 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 291 4 = ⟨3345097428, -58⟩ := by decide +kernel
private theorem sl_bc_11 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 295 4 = ⟨4080271896, -58⟩ := by decide +kernel
private theorem sl_bc_12 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 299 4 = ⟨3892365932, -58⟩ := by decide +kernel
private theorem sl_bc_13 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 303 4 = ⟨3524038331, -58⟩ := by decide +kernel
private theorem sl_bc_14 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 307 4 = ⟨3796427824, -58⟩ := by decide +kernel
private theorem sl_bc_15 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 311 4 = ⟨3580459425, -58⟩ := by decide +kernel
private theorem sl_bc_16 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 315 4 = ⟨2161441138, -57⟩ := by decide +kernel
private theorem sl_bc_17 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 319 4 = ⟨4062909118, -58⟩ := by decide +kernel
private theorem sl_bc_18 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 323 4 = ⟨3693741848, -58⟩ := by decide +kernel
private theorem sl_bc_19 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 327 4 = ⟨3459994578, -58⟩ := by decide +kernel
private theorem sl_bc_20 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 331 4 = ⟨4160248975, -58⟩ := by decide +kernel
private theorem sl_bc_21 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 335 4 = ⟨3894599389, -58⟩ := by decide +kernel
private theorem sl_bc_22 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 339 4 = ⟨3490057449, -58⟩ := by decide +kernel
private theorem sl_bc_23 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 343 4 = ⟨3723159300, -58⟩ := by decide +kernel
private theorem sl_bc_24 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 347 4 = ⟨3469002755, -58⟩ := by decide +kernel
private theorem sl_bc_25 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 351 4 = ⟨4165699151, -58⟩ := by decide +kernel
private theorem sl_bc_26 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 355 4 = ⟨3878450818, -58⟩ := by decide +kernel
private theorem sl_bc_27 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 359 4 = ⟨3509793361, -58⟩ := by decide +kernel
private theorem sl_bc_28 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 363 4 = ⟨2165843371, -57⟩ := by decide +kernel
private theorem sl_bc_29 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 367 4 = ⟨3910632772, -58⟩ := by decide +kernel
private theorem sl_bc_30 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 371 4 = ⟨3658770243, -58⟩ := by decide +kernel
private theorem sl_bc_31 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 375 4 = ⟨3271986515, -58⟩ := by decide +kernel
private theorem sl_bc_32 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 379 4 = ⟨4062498300, -58⟩ := by decide +kernel
private theorem sl_bc_33 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 383 4 = ⟨3649898612, -58⟩ := by decide +kernel
private theorem sl_bc_34 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 387 4 = ⟨2270658818, -57⟩ := by decide +kernel
private theorem sl_bc_35 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 391 4 = ⟨3044394823, -58⟩ := by decide +kernel
private theorem sl_bc_36 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 395 4 = ⟨3717568765, -58⟩ := by decide +kernel
private theorem sl_bc_37 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 399 3 = ⟨2262015134, -57⟩ := by decide +kernel
private theorem sl_bc_38 : evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 d_invT0_V2 402 37 = ⟨0, 0⟩ := by decide +kernel

private theorem sl_r2_0 : evalGlobalR2SliceV2 216 kBoundV2 1 99 = ⟨0, 0⟩ := by decide +kernel
private theorem sl_r2_1 : evalGlobalR2SliceV2 216 kBoundV2 100 80 = ⟨3623878656, -73⟩ := by decide +kernel
private theorem sl_r2_2 : evalGlobalR2SliceV2 216 kBoundV2 180 35 = ⟨2348810240, -73⟩ := by decide +kernel
private theorem sl_r2_3 : evalGlobalR2SliceV2 216 kBoundV2 215 13 = ⟨3599607416, -67⟩ := by decide +kernel
private theorem sl_r2_4 : evalGlobalR2SliceV2 216 kBoundV2 228 1 = ⟨3428961150, -68⟩ := by decide +kernel
private theorem sl_r2_5 : evalGlobalR2SliceV2 216 kBoundV2 229 1 = ⟨2179458534, -66⟩ := by decide +kernel
private theorem sl_r2_6 : evalGlobalR2SliceV2 216 kBoundV2 230 1 = ⟨2810302280, -65⟩ := by decide +kernel
private theorem sl_r2_7 : evalGlobalR2SliceV2 216 kBoundV2 231 1 = ⟨3645431189, -64⟩ := by decide +kernel
private theorem sl_r2_8 : evalGlobalR2SliceV2 216 kBoundV2 232 1 = ⟨2293976345, -62⟩ := by decide +kernel
private theorem sl_r2_9 : evalGlobalR2SliceV2 216 kBoundV2 233 1 = ⟨2763700035, -61⟩ := by decide +kernel
private theorem sl_r2_10 : evalGlobalR2SliceV2 216 kBoundV2 234 1 = ⟨2989870448, -60⟩ := by decide +kernel
private theorem sl_r2_11 : evalGlobalR2SliceV2 216 kBoundV2 235 1 = ⟨2517677429, -59⟩ := by decide +kernel
private theorem sl_r2_12 : evalGlobalR2SliceV2 216 kBoundV2 236 1 = ⟨2921198161, -59⟩ := by decide +kernel
private theorem sl_r2_13 : evalGlobalR2SliceV2 216 kBoundV2 237 1 = ⟨3305039152, -59⟩ := by decide +kernel
private theorem sl_r2_14 : evalGlobalR2SliceV2 216 kBoundV2 238 1 = ⟨3758067536, -59⟩ := by decide +kernel
private theorem sl_r2_15 : evalGlobalR2SliceV2 216 kBoundV2 239 1 = ⟨2153433616, -58⟩ := by decide +kernel
private theorem sl_r2_16 : evalGlobalR2SliceV2 216 kBoundV2 240 1 = ⟨2443425646, -58⟩ := by decide +kernel
private theorem sl_r2_17 : evalGlobalR2SliceV2 216 kBoundV2 241 1 = ⟨2795537608, -58⟩ := by decide +kernel
private theorem sl_r2_18 : evalGlobalR2SliceV2 216 kBoundV2 242 1 = ⟨3159999007, -58⟩ := by decide +kernel
private theorem sl_r2_19 : evalGlobalR2SliceV2 216 kBoundV2 243 1 = ⟨3559099700, -58⟩ := by decide +kernel
private theorem sl_r2_20 : evalGlobalR2SliceV2 216 kBoundV2 244 1 = ⟨3971356167, -58⟩ := by decide +kernel
private theorem sl_r2_21 : evalGlobalR2SliceV2 216 kBoundV2 245 1 = ⟨4266182138, -58⟩ := by decide +kernel
private theorem sl_r2_22 : evalGlobalR2SliceV2 216 kBoundV2 246 1 = ⟨2249899754, -57⟩ := by decide +kernel
private theorem sl_r2_23 : evalGlobalR2SliceV2 216 kBoundV2 247 1 = ⟨4143652651, -58⟩ := by decide +kernel
private theorem sl_r2_24 : evalGlobalR2SliceV2 216 kBoundV2 248 1 = ⟨3450197439, -58⟩ := by decide +kernel
private theorem sl_r2_25 : evalGlobalR2SliceV2 216 kBoundV2 249 1 = ⟨2730967232, -58⟩ := by decide +kernel
private theorem sl_r2_26 : evalGlobalR2SliceV2 216 kBoundV2 250 1 = ⟨3996482814, -59⟩ := by decide +kernel
private theorem sl_r2_27 : evalGlobalR2SliceV2 216 kBoundV2 251 1 = ⟨3053409267, -59⟩ := by decide +kernel
private theorem sl_r2_28 : evalGlobalR2SliceV2 216 kBoundV2 252 1 = ⟨2303126958, -59⟩ := by decide +kernel
private theorem sl_r2_29 : evalGlobalR2SliceV2 216 kBoundV2 253 1 = ⟨3732680452, -60⟩ := by decide +kernel
private theorem sl_r2_30 : evalGlobalR2SliceV2 216 kBoundV2 254 1 = ⟨2677582900, -60⟩ := by decide +kernel
private theorem sl_r2_31 : evalGlobalR2SliceV2 216 kBoundV2 255 1 = ⟨3296652480, -61⟩ := by decide +kernel
private theorem sl_r2_32 : evalGlobalR2SliceV2 216 kBoundV2 256 1 = ⟨3823107161, -62⟩ := by decide +kernel
private theorem sl_r2_33 : evalGlobalR2SliceV2 216 kBoundV2 257 1 = ⟨3823107161, -63⟩ := by decide +kernel
private theorem sl_r2_34 : evalGlobalR2SliceV2 216 kBoundV2 258 1 = ⟨3823107161, -64⟩ := by decide +kernel
private theorem sl_r2_35 : evalGlobalR2SliceV2 216 kBoundV2 259 1 = ⟨3823107161, -65⟩ := by decide +kernel
private theorem sl_r2_36 : evalGlobalR2SliceV2 216 kBoundV2 260 1 = ⟨3823107161, -66⟩ := by decide +kernel
private theorem sl_r2_37 : evalGlobalR2SliceV2 216 kBoundV2 261 1 = ⟨3823107161, -67⟩ := by decide +kernel
private theorem sl_r2_38 : evalGlobalR2SliceV2 216 kBoundV2 262 48 = ⟨3812409756, -67⟩ := by decide +kernel
private theorem sl_r2_39 : evalGlobalR2SliceV2 216 kBoundV2 310 60 = ⟨2394498659, -115⟩ := by decide +kernel
private theorem sl_r2_40 : evalGlobalR2SliceV2 216 kBoundV2 370 68 = ⟨2222887675, -176⟩ := by decide +kernel

theorem slicesAJ0_V2_cover : slicesCoverR10 0 439 slicesAJ0_V2 = true := by decide +kernel
theorem slicesBC_V2_cover : slicesCoverR10 218 439 slicesBC_V2 = true := by decide +kernel
theorem slicesR2_V2_cover : slicesCoverR10 1 438 slicesR2_V2 = true := by decide +kernel

theorem slicesAJ0_V2_all : ∀ sl ∈ slicesAJ0_V2,
    evalDropAJ0SliceV2 439 216 pw440R10 (((DyadicHi.ofRat 1000 1950).pow 7).shift (7 * (49 : Int))) sl.1 (sl.2.1 - sl.1) = sl.2.2 := by
  rw [d_invT0_V2_eq]; exact slices_all_cons sl_aj0_0 (slices_all_cons sl_aj0_1 (slices_all_cons sl_aj0_2 (slices_all_cons sl_aj0_3 (slices_all_cons sl_aj0_4 (slices_all_cons sl_aj0_5 (slices_all_cons sl_aj0_6 (slices_all_cons sl_aj0_7 (slices_all_cons sl_aj0_8 (slices_all_cons sl_aj0_9 (slices_all_cons sl_aj0_10 (slices_all_cons sl_aj0_11 (slices_all_cons sl_aj0_12 (slices_all_cons sl_aj0_13 (slices_all_cons sl_aj0_14 (slices_all_nil)))))))))))))))

theorem slicesBC_V2_all : ∀ sl ∈ slicesBC_V2,
    evalGlobalBCSliceV2 439 216 pw440R10 kBoundV2 (((DyadicHi.ofRat 1000 1950).pow 7).shift (7 * (49 : Int))) sl.1 (sl.2.1 - sl.1) = sl.2.2 := by
  rw [d_invT0_V2_eq]; exact slices_all_cons sl_bc_0 (slices_all_cons sl_bc_1 (slices_all_cons sl_bc_2 (slices_all_cons sl_bc_3 (slices_all_cons sl_bc_4 (slices_all_cons sl_bc_5 (slices_all_cons sl_bc_6 (slices_all_cons sl_bc_7 (slices_all_cons sl_bc_8 (slices_all_cons sl_bc_9 (slices_all_cons sl_bc_10 (slices_all_cons sl_bc_11 (slices_all_cons sl_bc_12 (slices_all_cons sl_bc_13 (slices_all_cons sl_bc_14 (slices_all_cons sl_bc_15 (slices_all_cons sl_bc_16 (slices_all_cons sl_bc_17 (slices_all_cons sl_bc_18 (slices_all_cons sl_bc_19 (slices_all_cons sl_bc_20 (slices_all_cons sl_bc_21 (slices_all_cons sl_bc_22 (slices_all_cons sl_bc_23 (slices_all_cons sl_bc_24 (slices_all_cons sl_bc_25 (slices_all_cons sl_bc_26 (slices_all_cons sl_bc_27 (slices_all_cons sl_bc_28 (slices_all_cons sl_bc_29 (slices_all_cons sl_bc_30 (slices_all_cons sl_bc_31 (slices_all_cons sl_bc_32 (slices_all_cons sl_bc_33 (slices_all_cons sl_bc_34 (slices_all_cons sl_bc_35 (slices_all_cons sl_bc_36 (slices_all_cons sl_bc_37 (slices_all_cons sl_bc_38 (slices_all_nil)))))))))))))))))))))))))))))))))))))))

theorem slicesR2_V2_all : ∀ sl ∈ slicesR2_V2,
    evalGlobalR2SliceV2 216 kBoundV2 sl.1 (sl.2.1 - sl.1) = sl.2.2 :=
  slices_all_cons sl_r2_0 (slices_all_cons sl_r2_1 (slices_all_cons sl_r2_2 (slices_all_cons sl_r2_3 (slices_all_cons sl_r2_4 (slices_all_cons sl_r2_5 (slices_all_cons sl_r2_6 (slices_all_cons sl_r2_7 (slices_all_cons sl_r2_8 (slices_all_cons sl_r2_9 (slices_all_cons sl_r2_10 (slices_all_cons sl_r2_11 (slices_all_cons sl_r2_12 (slices_all_cons sl_r2_13 (slices_all_cons sl_r2_14 (slices_all_cons sl_r2_15 (slices_all_cons sl_r2_16 (slices_all_cons sl_r2_17 (slices_all_cons sl_r2_18 (slices_all_cons sl_r2_19 (slices_all_cons sl_r2_20 (slices_all_cons sl_r2_21 (slices_all_cons sl_r2_22 (slices_all_cons sl_r2_23 (slices_all_cons sl_r2_24 (slices_all_cons sl_r2_25 (slices_all_cons sl_r2_26 (slices_all_cons sl_r2_27 (slices_all_cons sl_r2_28 (slices_all_cons sl_r2_29 (slices_all_cons sl_r2_30 (slices_all_cons sl_r2_31 (slices_all_cons sl_r2_32 (slices_all_cons sl_r2_33 (slices_all_cons sl_r2_34 (slices_all_cons sl_r2_35 (slices_all_cons sl_r2_36 (slices_all_cons sl_r2_37 (slices_all_cons sl_r2_38 (slices_all_cons sl_r2_39 (slices_all_cons sl_r2_40 (slices_all_nil)))))))))))))))))))))))))))))))))))))))))

theorem certV2_leRat :
    ((((evalK0ZeroQ1_440_R9 439 216 49 1950 1000).add (slicesSumR10 slicesAJ0_V2)).add
      (slicesSumR10 slicesBC_V2)).add (slicesSumR10 slicesR2_V2)).leRat 7347349179 (10 ^ 15) = true := by
  decide +kernel

end
end ShorECDLP.Entrant.SkywalkTail485
