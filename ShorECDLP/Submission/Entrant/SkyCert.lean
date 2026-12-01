import ShorECDLP.Submission.Entrant.ECDSAAdd.Part4

set_option Elab.async false

/-! Pure-math Skywalk tail certificates, split out of `Main` so they compile in parallel with the
`ECDSAAdd.Part2 … Prefix` chain (they depend only on `ECDSAAdd.Part1`). -/

namespace ShorECDLP.Entrant.LocalKernel
set_option maxRecDepth 16384

/-- Post-drop width schedule for `env460` (balanced comparison tree, `O(log n)` kernel lookup). -/
def env460PostW (i : Nat) : Nat :=
  if 460 ≤ i then 2 else
  (if i < 227 then (if i < 112 then (if i < 56 then 258
        else (if i < 83 then (if i < 68 then (if i < 62 then (if i < 59 then (if i < 58 then 257
                  else 256)
                else (if i < 61 then 255
                  else 254))
              else (if i < 65 then (if i < 64 then 253
                  else 252)
                else (if i < 67 then 251
                  else 250)))
            else (if i < 74 then (if i < 71 then (if i < 70 then 249
                  else 248)
                else (if i < 73 then 247
                  else 246))
              else (if i < 77 then (if i < 76 then 245
                  else 244)
                else (if i < 80 then (if i < 79 then 243
                    else 242)
                  else (if i < 82 then 241
                    else 240)))))
          else (if i < 97 then (if i < 89 then (if i < 86 then (if i < 85 then 239
                  else 238)
                else (if i < 88 then 237
                  else 236))
              else (if i < 92 then (if i < 91 then 235
                  else 234)
                else (if i < 94 then 233
                  else (if i < 95 then 232
                    else 231))))
            else (if i < 103 then (if i < 100 then (if i < 98 then 230
                  else 229)
                else (if i < 101 then 228
                  else 227))
              else (if i < 106 then (if i < 105 then 226
                  else 225)
                else (if i < 109 then (if i < 108 then 224
                    else 223)
                  else (if i < 111 then 222
                    else 221)))))))
      else (if i < 168 then (if i < 139 then (if i < 124 then (if i < 118 then (if i < 115 then (if i < 114 then 220
                  else 219)
                else (if i < 117 then 218
                  else 217))
              else (if i < 121 then (if i < 120 then 216
                  else 215)
                else (if i < 123 then 214
                  else 213)))
            else (if i < 130 then (if i < 127 then (if i < 126 then 212
                  else 211)
                else (if i < 129 then 210
                  else 209))
              else (if i < 133 then (if i < 132 then 208
                  else 207)
                else (if i < 136 then (if i < 135 then 206
                    else 205)
                  else (if i < 138 then 204
                    else 203)))))
          else (if i < 153 then (if i < 145 then (if i < 142 then (if i < 141 then 202
                  else 201)
                else (if i < 144 then 200
                  else 199))
              else (if i < 148 then (if i < 147 then 198
                  else 197)
                else (if i < 150 then 196
                  else (if i < 151 then 195
                    else 194))))
            else (if i < 160 then (if i < 156 then (if i < 154 then 193
                  else 192)
                else (if i < 157 then 191
                  else (if i < 159 then 190
                    else 189)))
              else (if i < 163 then (if i < 162 then 188
                  else 187)
                else (if i < 165 then 186
                  else (if i < 167 then 185
                    else 184))))))
        else (if i < 197 then (if i < 182 then (if i < 174 then (if i < 171 then (if i < 170 then 183
                  else 182)
                else (if i < 173 then 181
                  else 180))
              else (if i < 177 then (if i < 176 then 179
                  else 178)
                else (if i < 179 then 177
                  else (if i < 180 then 176
                    else 175))))
            else (if i < 189 then (if i < 185 then (if i < 183 then 174
                  else 173)
                else (if i < 186 then 172
                  else (if i < 188 then 171
                    else 170)))
              else (if i < 192 then (if i < 191 then 169
                  else 168)
                else (if i < 194 then 167
                  else (if i < 195 then 166
                    else 165)))))
          else (if i < 212 then (if i < 204 then (if i < 200 then (if i < 198 then 164
                  else 163)
                else (if i < 201 then 162
                  else (if i < 203 then 161
                    else 160)))
              else (if i < 207 then (if i < 206 then 159
                  else 158)
                else (if i < 209 then 157
                  else (if i < 210 then 156
                    else 155))))
            else (if i < 218 then (if i < 215 then (if i < 213 then 154
                  else 153)
                else (if i < 217 then 152
                  else 151))
              else (if i < 222 then (if i < 220 then 150
                  else 149)
                else (if i < 224 then 148
                  else 147)))))))
    else (if i < 343 then (if i < 316 then 146
        else (if i < 329 then (if i < 322 then (if i < 319 then (if i < 317 then 145
                else (if i < 318 then 144
                  else 143))
              else (if i < 320 then 142
                else (if i < 321 then 141
                  else 140)))
            else (if i < 325 then (if i < 323 then 139
                else (if i < 324 then 138
                  else 137))
              else (if i < 327 then (if i < 326 then 136
                  else 135)
                else (if i < 328 then 134
                  else 133))))
          else (if i < 336 then (if i < 332 then (if i < 330 then 132
                else (if i < 331 then 131
                  else 130))
              else (if i < 334 then (if i < 333 then 129
                  else 128)
                else (if i < 335 then 127
                  else 126)))
            else (if i < 339 then (if i < 337 then 125
                else (if i < 338 then 124
                  else 123))
              else (if i < 341 then (if i < 340 then 122
                  else 121)
                else (if i < 342 then 120
                  else 119))))))
      else (if i < 401 then (if i < 372 then (if i < 357 then (if i < 350 then (if i < 346 then (if i < 344 then 118
                  else (if i < 345 then 117
                    else 116))
                else (if i < 348 then (if i < 347 then 115
                    else 114)
                  else (if i < 349 then 113
                    else 112)))
              else (if i < 353 then (if i < 351 then 111
                  else (if i < 352 then 110
                    else 109))
                else (if i < 355 then (if i < 354 then 108
                    else 107)
                  else (if i < 356 then 106
                    else 105))))
            else (if i < 364 then (if i < 360 then (if i < 358 then 104
                  else (if i < 359 then 103
                    else 102))
                else (if i < 362 then (if i < 361 then 101
                    else 100)
                  else (if i < 363 then 99
                    else 98)))
              else (if i < 368 then (if i < 366 then (if i < 365 then 97
                    else 96)
                  else (if i < 367 then 95
                    else 94))
                else (if i < 370 then (if i < 369 then 93
                    else 92)
                  else (if i < 371 then 91
                    else 90)))))
          else (if i < 386 then (if i < 379 then (if i < 375 then (if i < 373 then 89
                  else (if i < 374 then 88
                    else 87))
                else (if i < 377 then (if i < 376 then 86
                    else 85)
                  else (if i < 378 then 84
                    else 83)))
              else (if i < 382 then (if i < 380 then 82
                  else (if i < 381 then 81
                    else 80))
                else (if i < 384 then (if i < 383 then 79
                    else 78)
                  else (if i < 385 then 77
                    else 76))))
            else (if i < 393 then (if i < 389 then (if i < 387 then 75
                  else (if i < 388 then 74
                    else 73))
                else (if i < 391 then (if i < 390 then 72
                    else 71)
                  else (if i < 392 then 70
                    else 69)))
              else (if i < 397 then (if i < 395 then (if i < 394 then 68
                    else 67)
                  else (if i < 396 then 66
                    else 65))
                else (if i < 399 then (if i < 398 then 64
                    else 63)
                  else (if i < 400 then 62
                    else 61))))))
        else (if i < 430 then (if i < 415 then (if i < 408 then (if i < 404 then (if i < 402 then 60
                  else (if i < 403 then 59
                    else 58))
                else (if i < 406 then (if i < 405 then 57
                    else 56)
                  else (if i < 407 then 55
                    else 54)))
              else (if i < 411 then (if i < 409 then 53
                  else (if i < 410 then 52
                    else 51))
                else (if i < 413 then (if i < 412 then 50
                    else 49)
                  else (if i < 414 then 48
                    else 47))))
            else (if i < 422 then (if i < 418 then (if i < 416 then 46
                  else (if i < 417 then 45
                    else 44))
                else (if i < 420 then (if i < 419 then 43
                    else 42)
                  else (if i < 421 then 41
                    else 40)))
              else (if i < 426 then (if i < 424 then (if i < 423 then 39
                    else 38)
                  else (if i < 425 then 37
                    else 36))
                else (if i < 428 then (if i < 427 then 35
                    else 34)
                  else (if i < 429 then 33
                    else 32)))))
          else (if i < 445 then (if i < 437 then (if i < 433 then (if i < 431 then 31
                  else (if i < 432 then 30
                    else 29))
                else (if i < 435 then (if i < 434 then 28
                    else 27)
                  else (if i < 436 then 26
                    else 25)))
              else (if i < 441 then (if i < 439 then (if i < 438 then 24
                    else 23)
                  else (if i < 440 then 22
                    else 21))
                else (if i < 443 then (if i < 442 then 20
                    else 19)
                  else (if i < 444 then 18
                    else 17))))
            else (if i < 452 then (if i < 448 then (if i < 446 then 16
                  else (if i < 447 then 15
                    else 14))
                else (if i < 450 then (if i < 449 then 13
                    else 12)
                  else (if i < 451 then 11
                    else 10)))
              else (if i < 456 then (if i < 454 then (if i < 453 then 9
                    else 8)
                  else (if i < 455 then 7
                    else 6))
                else (if i < 458 then (if i < 457 then 5
                    else 4)
                  else (if i < 459 then 3
                    else 2)))))))))

theorem env460PostW_inner : ∀ i < 459, 3 ≤ env460PostW i := by decide +kernel
theorem env460PostW_bounds : ∀ i < 460, 2 ≤ env460PostW i ∧ env460PostW i ≤ 258 ∧ env460PostW i ≤ 460 - i + 1 := by decide +kernel
theorem env460PostW_step : ∀ i < 460, 1 ≤ i → env460PostW i ≤ env460PostW (i - 1) ∧ env460PostW (i - 1) ≤ env460PostW i + 1 := by decide +kernel

/-- Post-drop width schedule for `env485` (balanced comparison tree, `O(log n)` kernel lookup). -/
def env485PostW (i : Nat) : Nat :=
  if 485 ≤ i then 2 else
  (if i < 241 then (if i < 120 then (if i < 87 then 258
        else (if i < 102 then (if i < 93 then (if i < 90 then (if i < 89 then 257
                else 256)
              else (if i < 92 then 255
                else 254))
            else (if i < 96 then (if i < 95 then 253
                else 252)
              else (if i < 99 then (if i < 98 then 251
                  else 250)
                else (if i < 101 then 249
                  else 248))))
          else (if i < 111 then (if i < 105 then (if i < 104 then 247
                else 246)
              else (if i < 108 then (if i < 107 then 245
                  else 244)
                else (if i < 110 then 243
                  else 242)))
            else (if i < 114 then (if i < 113 then 241
                else 240)
              else (if i < 117 then (if i < 116 then 239
                  else 238)
                else (if i < 119 then 237
                  else 236))))))
      else (if i < 179 then (if i < 149 then (if i < 134 then (if i < 126 then (if i < 123 then (if i < 122 then 235
                  else 234)
                else (if i < 125 then 233
                  else 232))
              else (if i < 129 then (if i < 128 then 231
                  else 230)
                else (if i < 131 then 229
                  else (if i < 132 then 228
                    else 227))))
            else (if i < 141 then (if i < 137 then (if i < 135 then 226
                  else 225)
                else (if i < 138 then 224
                  else (if i < 140 then 223
                    else 222)))
              else (if i < 144 then (if i < 143 then 221
                  else 220)
                else (if i < 146 then 219
                  else (if i < 148 then 218
                    else 217)))))
          else (if i < 164 then (if i < 155 then (if i < 152 then (if i < 151 then 216
                  else 215)
                else (if i < 154 then 214
                  else 213))
              else (if i < 158 then (if i < 157 then 212
                  else 211)
                else (if i < 161 then (if i < 160 then 210
                    else 209)
                  else (if i < 163 then 208
                    else 207))))
            else (if i < 170 then (if i < 167 then (if i < 166 then 206
                  else 205)
                else (if i < 169 then 204
                  else 203))
              else (if i < 173 then (if i < 172 then 202
                  else 201)
                else (if i < 176 then (if i < 175 then 200
                    else 199)
                  else (if i < 178 then 198
                    else 197))))))
        else (if i < 210 then (if i < 194 then (if i < 185 then (if i < 182 then (if i < 181 then 196
                  else 195)
                else (if i < 184 then 194
                  else 193))
              else (if i < 188 then (if i < 187 then 192
                  else 191)
                else (if i < 191 then (if i < 190 then 190
                    else 189)
                  else (if i < 193 then 188
                    else 187))))
            else (if i < 202 then (if i < 197 then (if i < 196 then 186
                  else 185)
                else (if i < 199 then 184
                  else (if i < 200 then 183
                    else 182)))
              else (if i < 205 then (if i < 203 then 181
                  else 180)
                else (if i < 207 then 179
                  else (if i < 208 then 178
                    else 177)))))
          else (if i < 225 then (if i < 217 then (if i < 213 then (if i < 211 then 176
                  else 175)
                else (if i < 214 then 174
                  else (if i < 216 then 173
                    else 172)))
              else (if i < 220 then (if i < 219 then 171
                  else 170)
                else (if i < 222 then 169
                  else (if i < 223 then 168
                    else 167))))
            else (if i < 232 then (if i < 228 then (if i < 226 then 166
                  else 165)
                else (if i < 229 then 164
                  else (if i < 231 then 163
                    else 162)))
              else (if i < 236 then (if i < 234 then 161
                  else 160)
                else (if i < 238 then 159
                  else 158)))))))
    else (if i < 363 then (if i < 330 then 157
        else (if i < 346 then (if i < 338 then (if i < 334 then (if i < 332 then (if i < 331 then 156
                  else 155)
                else (if i < 333 then 154
                  else 153))
              else (if i < 336 then (if i < 335 then 152
                  else 151)
                else (if i < 337 then 150
                  else 149)))
            else (if i < 342 then (if i < 340 then (if i < 339 then 148
                  else 147)
                else (if i < 341 then 146
                  else 145))
              else (if i < 344 then (if i < 343 then 144
                  else 143)
                else (if i < 345 then 142
                  else 141))))
          else (if i < 354 then (if i < 350 then (if i < 348 then (if i < 347 then 140
                  else 139)
                else (if i < 349 then 138
                  else 137))
              else (if i < 352 then (if i < 351 then 136
                  else 135)
                else (if i < 353 then 134
                  else 133)))
            else (if i < 358 then (if i < 356 then (if i < 355 then 132
                  else 131)
                else (if i < 357 then 130
                  else 129))
              else (if i < 360 then (if i < 359 then 128
                  else 127)
                else (if i < 361 then 126
                  else (if i < 362 then 125
                    else 124)))))))
      else (if i < 424 then (if i < 393 then (if i < 378 then (if i < 370 then (if i < 366 then (if i < 364 then 123
                  else (if i < 365 then 122
                    else 121))
                else (if i < 368 then (if i < 367 then 120
                    else 119)
                  else (if i < 369 then 118
                    else 117)))
              else (if i < 374 then (if i < 372 then (if i < 371 then 116
                    else 115)
                  else (if i < 373 then 114
                    else 113))
                else (if i < 376 then (if i < 375 then 112
                    else 111)
                  else (if i < 377 then 110
                    else 109))))
            else (if i < 385 then (if i < 381 then (if i < 379 then 108
                  else (if i < 380 then 107
                    else 106))
                else (if i < 383 then (if i < 382 then 105
                    else 104)
                  else (if i < 384 then 103
                    else 102)))
              else (if i < 389 then (if i < 387 then (if i < 386 then 101
                    else 100)
                  else (if i < 388 then 99
                    else 98))
                else (if i < 391 then (if i < 390 then 97
                    else 96)
                  else (if i < 392 then 95
                    else 94)))))
          else (if i < 408 then (if i < 400 then (if i < 396 then (if i < 394 then 93
                  else (if i < 395 then 92
                    else 91))
                else (if i < 398 then (if i < 397 then 90
                    else 89)
                  else (if i < 399 then 88
                    else 87)))
              else (if i < 404 then (if i < 402 then (if i < 401 then 86
                    else 85)
                  else (if i < 403 then 84
                    else 83))
                else (if i < 406 then (if i < 405 then 82
                    else 81)
                  else (if i < 407 then 80
                    else 79))))
            else (if i < 416 then (if i < 412 then (if i < 410 then (if i < 409 then 78
                    else 77)
                  else (if i < 411 then 76
                    else 75))
                else (if i < 414 then (if i < 413 then 74
                    else 73)
                  else (if i < 415 then 72
                    else 71)))
              else (if i < 420 then (if i < 418 then (if i < 417 then 70
                    else 69)
                  else (if i < 419 then 68
                    else 67))
                else (if i < 422 then (if i < 421 then 66
                    else 65)
                  else (if i < 423 then 64
                    else 63))))))
        else (if i < 454 then (if i < 439 then (if i < 431 then (if i < 427 then (if i < 425 then 62
                  else (if i < 426 then 61
                    else 60))
                else (if i < 429 then (if i < 428 then 59
                    else 58)
                  else (if i < 430 then 57
                    else 56)))
              else (if i < 435 then (if i < 433 then (if i < 432 then 55
                    else 54)
                  else (if i < 434 then 53
                    else 52))
                else (if i < 437 then (if i < 436 then 51
                    else 50)
                  else (if i < 438 then 49
                    else 48))))
            else (if i < 446 then (if i < 442 then (if i < 440 then 47
                  else (if i < 441 then 46
                    else 45))
                else (if i < 444 then (if i < 443 then 44
                    else 43)
                  else (if i < 445 then 42
                    else 41)))
              else (if i < 450 then (if i < 448 then (if i < 447 then 40
                    else 39)
                  else (if i < 449 then 38
                    else 37))
                else (if i < 452 then (if i < 451 then 36
                    else 35)
                  else (if i < 453 then 34
                    else 33)))))
          else (if i < 469 then (if i < 461 then (if i < 457 then (if i < 455 then 32
                  else (if i < 456 then 31
                    else 30))
                else (if i < 459 then (if i < 458 then 29
                    else 28)
                  else (if i < 460 then 27
                    else 26)))
              else (if i < 465 then (if i < 463 then (if i < 462 then 25
                    else 24)
                  else (if i < 464 then 23
                    else 22))
                else (if i < 467 then (if i < 466 then 21
                    else 20)
                  else (if i < 468 then 19
                    else 18))))
            else (if i < 477 then (if i < 473 then (if i < 471 then (if i < 470 then 17
                    else 16)
                  else (if i < 472 then 15
                    else 14))
                else (if i < 475 then (if i < 474 then 13
                    else 12)
                  else (if i < 476 then 11
                    else 10)))
              else (if i < 481 then (if i < 479 then (if i < 478 then 9
                    else 8)
                  else (if i < 480 then 7
                    else 6))
                else (if i < 483 then (if i < 482 then 5
                    else 4)
                  else (if i < 484 then 3
                    else 2)))))))))

theorem env485PostW_inner : ∀ i < 484, 3 ≤ env485PostW i := by decide +kernel
theorem env485PostW_bounds : ∀ i < 485, 2 ≤ env485PostW i ∧ env485PostW i ≤ 258 ∧ env485PostW i ≤ 485 - i + 1 := by decide +kernel
theorem env485PostW_step : ∀ i < 485, 1 ≤ i → env485PostW i ≤ env485PostW (i - 1) ∧ env485PostW (i - 1) ≤ env485PostW i + 1 := by decide +kernel

/-- Post-drop width schedule for `env500` (balanced comparison tree, `O(log n)` kernel lookup). -/
def env500PostW (i : Nat) : Nat :=
  if 495 ≤ i then 2 else
  (if i < 246 then (if i < 123 then (if i < 113 then 258
        else (if i < 117 then (if i < 114 then 257
            else (if i < 116 then 256
              else 255))
          else (if i < 120 then (if i < 119 then 254
              else 253)
            else (if i < 122 then 252
              else 251))))
      else (if i < 184 then (if i < 152 then (if i < 137 then (if i < 130 then (if i < 125 then 250
                else (if i < 127 then 249
                  else (if i < 128 then 248
                    else 247)))
              else (if i < 133 then (if i < 131 then 246
                  else 245)
                else (if i < 134 then 244
                  else (if i < 136 then 243
                    else 242))))
            else (if i < 143 then (if i < 140 then (if i < 139 then 241
                  else 240)
                else (if i < 142 then 239
                  else 238))
              else (if i < 146 then (if i < 145 then 237
                  else 236)
                else (if i < 149 then (if i < 148 then 235
                    else 234)
                  else (if i < 151 then 233
                    else 232)))))
          else (if i < 167 then (if i < 158 then (if i < 155 then (if i < 154 then 231
                  else 230)
                else (if i < 157 then 229
                  else 228))
              else (if i < 161 then (if i < 160 then 227
                  else 226)
                else (if i < 164 then (if i < 163 then 225
                    else 224)
                  else (if i < 166 then 223
                    else 222))))
            else (if i < 175 then (if i < 170 then (if i < 169 then 221
                  else 220)
                else (if i < 172 then 219
                  else (if i < 173 then 218
                    else 217)))
              else (if i < 179 then (if i < 176 then 216
                  else (if i < 178 then 215
                    else 214))
                else (if i < 181 then 213
                  else (if i < 182 then 212
                    else 211))))))
        else (if i < 214 then (if i < 199 then (if i < 190 then (if i < 187 then (if i < 186 then 210
                  else 209)
                else (if i < 189 then 208
                  else 207))
              else (if i < 193 then (if i < 192 then 206
                  else 205)
                else (if i < 196 then (if i < 195 then 204
                    else 203)
                  else (if i < 198 then 202
                    else 201))))
            else (if i < 205 then (if i < 202 then (if i < 201 then 200
                  else 199)
                else (if i < 204 then 198
                  else 197))
              else (if i < 208 then (if i < 207 then 196
                  else 195)
                else (if i < 211 then (if i < 210 then 194
                    else 193)
                  else (if i < 213 then 192
                    else 191)))))
          else (if i < 229 then (if i < 220 then (if i < 217 then (if i < 216 then 190
                  else 189)
                else (if i < 219 then 188
                  else 187))
              else (if i < 223 then (if i < 222 then 186
                  else 185)
                else (if i < 226 then (if i < 225 then 184
                    else 183)
                  else (if i < 228 then 182
                    else 181))))
            else (if i < 237 then (if i < 232 then (if i < 231 then 180
                  else 179)
                else (if i < 234 then 178
                  else (if i < 235 then 177
                    else 176)))
              else (if i < 240 then (if i < 238 then 175
                  else 174)
                else (if i < 243 then (if i < 242 then 173
                    else 172)
                  else (if i < 245 then 171
                    else 170))))))))
    else (if i < 370 then (if i < 332 then (if i < 255 then (if i < 250 then (if i < 248 then 169
              else 168)
            else (if i < 252 then 167
              else 166))
          else 165)
        else (if i < 351 then (if i < 341 then (if i < 336 then (if i < 334 then (if i < 333 then 164
                  else 163)
                else (if i < 335 then 162
                  else 161))
              else (if i < 338 then (if i < 337 then 160
                  else 159)
                else (if i < 339 then 158
                  else (if i < 340 then 157
                    else 156))))
            else (if i < 346 then (if i < 343 then (if i < 342 then 155
                  else 154)
                else (if i < 344 then 153
                  else (if i < 345 then 152
                    else 151)))
              else (if i < 348 then (if i < 347 then 150
                  else 149)
                else (if i < 349 then 148
                  else (if i < 350 then 147
                    else 146)))))
          else (if i < 360 then (if i < 355 then (if i < 353 then (if i < 352 then 145
                  else 144)
                else (if i < 354 then 143
                  else 142))
              else (if i < 357 then (if i < 356 then 141
                  else 140)
                else (if i < 358 then 139
                  else (if i < 359 then 138
                    else 137))))
            else (if i < 365 then (if i < 362 then (if i < 361 then 136
                  else 135)
                else (if i < 363 then 134
                  else (if i < 364 then 133
                    else 132)))
              else (if i < 367 then (if i < 366 then 131
                  else 130)
                else (if i < 368 then 129
                  else (if i < 369 then 128
                    else 127)))))))
      else (if i < 432 then (if i < 401 then (if i < 385 then (if i < 377 then (if i < 373 then (if i < 371 then 126
                  else (if i < 372 then 125
                    else 124))
                else (if i < 375 then (if i < 374 then 123
                    else 122)
                  else (if i < 376 then 121
                    else 120)))
              else (if i < 381 then (if i < 379 then (if i < 378 then 119
                    else 118)
                  else (if i < 380 then 117
                    else 116))
                else (if i < 383 then (if i < 382 then 115
                    else 114)
                  else (if i < 384 then 113
                    else 112))))
            else (if i < 393 then (if i < 389 then (if i < 387 then (if i < 386 then 111
                    else 110)
                  else (if i < 388 then 109
                    else 108))
                else (if i < 391 then (if i < 390 then 107
                    else 106)
                  else (if i < 392 then 105
                    else 104)))
              else (if i < 397 then (if i < 395 then (if i < 394 then 103
                    else 102)
                  else (if i < 396 then 101
                    else 100))
                else (if i < 399 then (if i < 398 then 99
                    else 98)
                  else (if i < 400 then 97
                    else 96)))))
          else (if i < 416 then (if i < 408 then (if i < 404 then (if i < 402 then 95
                  else (if i < 403 then 94
                    else 93))
                else (if i < 406 then (if i < 405 then 92
                    else 91)
                  else (if i < 407 then 90
                    else 89)))
              else (if i < 412 then (if i < 410 then (if i < 409 then 88
                    else 87)
                  else (if i < 411 then 86
                    else 85))
                else (if i < 414 then (if i < 413 then 84
                    else 83)
                  else (if i < 415 then 82
                    else 81))))
            else (if i < 424 then (if i < 420 then (if i < 418 then (if i < 417 then 80
                    else 79)
                  else (if i < 419 then 78
                    else 77))
                else (if i < 422 then (if i < 421 then 76
                    else 75)
                  else (if i < 423 then 74
                    else 73)))
              else (if i < 428 then (if i < 426 then (if i < 425 then 72
                    else 71)
                  else (if i < 427 then 70
                    else 69))
                else (if i < 430 then (if i < 429 then 68
                    else 67)
                  else (if i < 431 then 66
                    else 65))))))
        else (if i < 463 then (if i < 447 then (if i < 439 then (if i < 435 then (if i < 433 then 64
                  else (if i < 434 then 63
                    else 62))
                else (if i < 437 then (if i < 436 then 61
                    else 60)
                  else (if i < 438 then 59
                    else 58)))
              else (if i < 443 then (if i < 441 then (if i < 440 then 57
                    else 56)
                  else (if i < 442 then 55
                    else 54))
                else (if i < 445 then (if i < 444 then 53
                    else 52)
                  else (if i < 446 then 51
                    else 50))))
            else (if i < 455 then (if i < 451 then (if i < 449 then (if i < 448 then 49
                    else 48)
                  else (if i < 450 then 47
                    else 46))
                else (if i < 453 then (if i < 452 then 45
                    else 44)
                  else (if i < 454 then 43
                    else 42)))
              else (if i < 459 then (if i < 457 then (if i < 456 then 41
                    else 40)
                  else (if i < 458 then 39
                    else 38))
                else (if i < 461 then (if i < 460 then 37
                    else 36)
                  else (if i < 462 then 35
                    else 34)))))
          else (if i < 479 then (if i < 471 then (if i < 467 then (if i < 465 then (if i < 464 then 33
                    else 32)
                  else (if i < 466 then 31
                    else 30))
                else (if i < 469 then (if i < 468 then 29
                    else 28)
                  else (if i < 470 then 27
                    else 26)))
              else (if i < 475 then (if i < 473 then (if i < 472 then 25
                    else 24)
                  else (if i < 474 then 23
                    else 22))
                else (if i < 477 then (if i < 476 then 21
                    else 20)
                  else (if i < 478 then 19
                    else 18))))
            else (if i < 487 then (if i < 483 then (if i < 481 then (if i < 480 then 17
                    else 16)
                  else (if i < 482 then 15
                    else 14))
                else (if i < 485 then (if i < 484 then 13
                    else 12)
                  else (if i < 486 then 11
                    else 10)))
              else (if i < 491 then (if i < 489 then (if i < 488 then 9
                    else 8)
                  else (if i < 490 then 7
                    else 6))
                else (if i < 493 then (if i < 492 then 5
                    else 4)
                  else (if i < 494 then 3
                    else 2)))))))))

theorem env500PostW_inner : ∀ i < 494, 3 ≤ env500PostW i := by decide +kernel
theorem env500PostW_bounds : ∀ i < 495, 2 ≤ env500PostW i ∧ env500PostW i ≤ 258 ∧ env500PostW i ≤ 495 - i + 1 := by decide +kernel
theorem env500PostW_step : ∀ i < 495, 1 ≤ i → env500PostW i ≤ env500PostW (i - 1) ∧ env500PostW (i - 1) ≤ env500PostW i + 1 := by decide +kernel

/-- Post-drop width schedule for `env510` (balanced comparison tree, `O(log n)` kernel lookup). -/
def env510PostW (i : Nat) : Nat :=
  if 510 ≤ i then 2 else
  (if i < 254 then (if i < 143 then 258
      else (if i < 198 then (if i < 169 then (if i < 156 then (if i < 148 then (if i < 145 then 257
                else (if i < 147 then 256
                  else 255))
              else (if i < 151 then (if i < 150 then 254
                  else 253)
                else (if i < 153 then 252
                  else (if i < 154 then 251
                    else 250))))
            else (if i < 162 then (if i < 159 then (if i < 157 then 249
                  else 248)
                else (if i < 160 then 247
                  else 246))
              else (if i < 165 then (if i < 163 then 245
                  else 244)
                else (if i < 166 then 243
                  else (if i < 168 then 242
                    else 241)))))
          else (if i < 183 then (if i < 175 then (if i < 172 then (if i < 171 then 240
                  else 239)
                else (if i < 174 then 238
                  else 237))
              else (if i < 178 then (if i < 177 then 236
                  else 235)
                else (if i < 180 then 234
                  else (if i < 181 then 233
                    else 232))))
            else (if i < 189 then (if i < 186 then (if i < 185 then 231
                  else 230)
                else (if i < 188 then 229
                  else 228))
              else (if i < 192 then (if i < 191 then 227
                  else 226)
                else (if i < 195 then (if i < 194 then 225
                    else 224)
                  else (if i < 197 then 223
                    else 222))))))
        else (if i < 225 then (if i < 210 then (if i < 204 then (if i < 201 then (if i < 200 then 221
                  else 220)
                else (if i < 203 then 219
                  else 218))
              else (if i < 207 then (if i < 206 then 217
                  else 216)
                else (if i < 209 then 215
                  else 214)))
            else (if i < 216 then (if i < 213 then (if i < 212 then 213
                  else 212)
                else (if i < 215 then 211
                  else 210))
              else (if i < 219 then (if i < 218 then 209
                  else 208)
                else (if i < 222 then (if i < 221 then 207
                    else 206)
                  else (if i < 224 then 205
                    else 204)))))
          else (if i < 239 then (if i < 231 then (if i < 228 then (if i < 227 then 203
                  else 202)
                else (if i < 230 then 201
                  else 200))
              else (if i < 234 then (if i < 233 then 199
                  else 198)
                else (if i < 236 then 197
                  else (if i < 237 then 196
                    else 195))))
            else (if i < 245 then (if i < 242 then (if i < 240 then 194
                  else 193)
                else (if i < 244 then 192
                  else 191))
              else (if i < 248 then (if i < 247 then 190
                  else 189)
                else (if i < 251 then (if i < 250 then 188
                    else 187)
                  else (if i < 253 then 186
                    else 185))))))))
    else (if i < 382 then (if i < 336 then (if i < 269 then (if i < 260 then (if i < 257 then (if i < 256 then 184
                else 183)
              else (if i < 259 then 182
                else 181))
            else (if i < 264 then (if i < 262 then 180
                else 179)
              else (if i < 266 then 178
                else 177)))
          else 176)
        else (if i < 359 then (if i < 347 then (if i < 341 then (if i < 338 then (if i < 337 then 175
                  else 174)
                else (if i < 339 then 173
                  else (if i < 340 then 172
                    else 171)))
              else (if i < 344 then (if i < 342 then 170
                  else (if i < 343 then 169
                    else 168))
                else (if i < 345 then 167
                  else (if i < 346 then 166
                    else 165))))
            else (if i < 353 then (if i < 350 then (if i < 348 then 164
                  else (if i < 349 then 163
                    else 162))
                else (if i < 351 then 161
                  else (if i < 352 then 160
                    else 159)))
              else (if i < 356 then (if i < 354 then 158
                  else (if i < 355 then 157
                    else 156))
                else (if i < 357 then 155
                  else (if i < 358 then 154
                    else 153)))))
          else (if i < 370 then (if i < 364 then (if i < 361 then (if i < 360 then 152
                  else 151)
                else (if i < 362 then 150
                  else (if i < 363 then 149
                    else 148)))
              else (if i < 367 then (if i < 365 then 147
                  else (if i < 366 then 146
                    else 145))
                else (if i < 368 then 144
                  else (if i < 369 then 143
                    else 142))))
            else (if i < 376 then (if i < 373 then (if i < 371 then 141
                  else (if i < 372 then 140
                    else 139))
                else (if i < 374 then 138
                  else (if i < 375 then 137
                    else 136)))
              else (if i < 379 then (if i < 377 then 135
                  else (if i < 378 then 134
                    else 133))
                else (if i < 380 then 132
                  else (if i < 381 then 131
                    else 130)))))))
      else (if i < 446 then (if i < 414 then (if i < 398 then (if i < 390 then (if i < 386 then (if i < 384 then (if i < 383 then 129
                    else 128)
                  else (if i < 385 then 127
                    else 126))
                else (if i < 388 then (if i < 387 then 125
                    else 124)
                  else (if i < 389 then 123
                    else 122)))
              else (if i < 394 then (if i < 392 then (if i < 391 then 121
                    else 120)
                  else (if i < 393 then 119
                    else 118))
                else (if i < 396 then (if i < 395 then 117
                    else 116)
                  else (if i < 397 then 115
                    else 114))))
            else (if i < 406 then (if i < 402 then (if i < 400 then (if i < 399 then 113
                    else 112)
                  else (if i < 401 then 111
                    else 110))
                else (if i < 404 then (if i < 403 then 109
                    else 108)
                  else (if i < 405 then 107
                    else 106)))
              else (if i < 410 then (if i < 408 then (if i < 407 then 105
                    else 104)
                  else (if i < 409 then 103
                    else 102))
                else (if i < 412 then (if i < 411 then 101
                    else 100)
                  else (if i < 413 then 99
                    else 98)))))
          else (if i < 430 then (if i < 422 then (if i < 418 then (if i < 416 then (if i < 415 then 97
                    else 96)
                  else (if i < 417 then 95
                    else 94))
                else (if i < 420 then (if i < 419 then 93
                    else 92)
                  else (if i < 421 then 91
                    else 90)))
              else (if i < 426 then (if i < 424 then (if i < 423 then 89
                    else 88)
                  else (if i < 425 then 87
                    else 86))
                else (if i < 428 then (if i < 427 then 85
                    else 84)
                  else (if i < 429 then 83
                    else 82))))
            else (if i < 438 then (if i < 434 then (if i < 432 then (if i < 431 then 81
                    else 80)
                  else (if i < 433 then 79
                    else 78))
                else (if i < 436 then (if i < 435 then 77
                    else 76)
                  else (if i < 437 then 75
                    else 74)))
              else (if i < 442 then (if i < 440 then (if i < 439 then 73
                    else 72)
                  else (if i < 441 then 71
                    else 70))
                else (if i < 444 then (if i < 443 then 69
                    else 68)
                  else (if i < 445 then 67
                    else 66))))))
        else (if i < 478 then (if i < 462 then (if i < 454 then (if i < 450 then (if i < 448 then (if i < 447 then 65
                    else 64)
                  else (if i < 449 then 63
                    else 62))
                else (if i < 452 then (if i < 451 then 61
                    else 60)
                  else (if i < 453 then 59
                    else 58)))
              else (if i < 458 then (if i < 456 then (if i < 455 then 57
                    else 56)
                  else (if i < 457 then 55
                    else 54))
                else (if i < 460 then (if i < 459 then 53
                    else 52)
                  else (if i < 461 then 51
                    else 50))))
            else (if i < 470 then (if i < 466 then (if i < 464 then (if i < 463 then 49
                    else 48)
                  else (if i < 465 then 47
                    else 46))
                else (if i < 468 then (if i < 467 then 45
                    else 44)
                  else (if i < 469 then 43
                    else 42)))
              else (if i < 474 then (if i < 472 then (if i < 471 then 41
                    else 40)
                  else (if i < 473 then 39
                    else 38))
                else (if i < 476 then (if i < 475 then 37
                    else 36)
                  else (if i < 477 then 35
                    else 34)))))
          else (if i < 494 then (if i < 486 then (if i < 482 then (if i < 480 then (if i < 479 then 33
                    else 32)
                  else (if i < 481 then 31
                    else 30))
                else (if i < 484 then (if i < 483 then 29
                    else 28)
                  else (if i < 485 then 27
                    else 26)))
              else (if i < 490 then (if i < 488 then (if i < 487 then 25
                    else 24)
                  else (if i < 489 then 23
                    else 22))
                else (if i < 492 then (if i < 491 then 21
                    else 20)
                  else (if i < 493 then 19
                    else 18))))
            else (if i < 502 then (if i < 498 then (if i < 496 then (if i < 495 then 17
                    else 16)
                  else (if i < 497 then 15
                    else 14))
                else (if i < 500 then (if i < 499 then 13
                    else 12)
                  else (if i < 501 then 11
                    else 10)))
              else (if i < 506 then (if i < 504 then (if i < 503 then 9
                    else 8)
                  else (if i < 505 then 7
                    else 6))
                else (if i < 508 then (if i < 507 then 5
                    else 4)
                  else (if i < 509 then 3
                    else 2)))))))))

theorem env510PostW_inner : ∀ i < 509, 3 ≤ env510PostW i := by decide +kernel
theorem env510PostW_bounds : ∀ i < 510, 2 ≤ env510PostW i ∧ env510PostW i ≤ 258 ∧ env510PostW i ≤ 510 - i + 1 := by decide +kernel
theorem env510PostW_step : ∀ i < 510, 1 ≤ i → env510PostW i ≤ env510PostW (i - 1) ∧ env510PostW (i - 1) ≤ env510PostW i + 1 := by decide +kernel

end ShorECDLP.Entrant.LocalKernel

/-! ### Skywalk adaptive-envelope tail cardinality bounds (`env460`, `env465`, `env485`, `env500`, `env510`) -/

/-! ### Skywalk adaptive-envelope tail cardinality bounds (Wave 11: `env460`, `env465`, `env485`, `env500`, `env510`) -/

namespace ShorECDLP.Entrant.SkywalkTail485
open ECDSAAdd ECDSAAdd.SkywalkNat
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ### 1. Exact step kinds, adjoint forward/backward recurrences, linear invariants, and martingales -/

inductive StepKind where
  | E | O0 | O1
  deriving DecidableEq

def allKinds : List StepKind := [.E, .O0, .O1]
def eo0Kinds : List StepKind := [.E, .O0]

def stepKind (z : SkywalkNat.State) : StepKind :=
  if z.u % 2 = 0 then .E
  else if z.v ≤ z.u then .O0
  else .O1

def stepF : StepKind → Nat × Nat → Nat × Nat
  | .E,  (C, D) => (2 * C, D)
  | .O0, (C, D) => (2 * C, C + D)
  | .O1, (C, D) => (2 * D, C + D)

def stepB : StepKind → Nat × Nat → Nat × Nat
  | .E,  (u, v) => (2 * u, v)
  | .O0, (u, v) => (2 * u + v, v)
  | .O1, (u, v) => (v, 2 * u + v)

def runF (p : Nat × Nat) (γ : List StepKind) : Nat × Nat :=
  γ.foldl (fun q k => stepF k q) p

def runB (p : Nat × Nat) (γ : List StepKind) : Nat × Nat :=
  γ.foldr stepB p

def runBL (p : Nat × Nat) (γ : List StepKind) : Nat × Nat :=
  γ.foldl (fun q k => stepB k q) p

theorem runF_nil (p : Nat × Nat) : runF p List.nil = p := rfl
theorem runF_cons (p : Nat × Nat) (k : StepKind) (γ : List StepKind) :
    runF p (k :: γ) = runF (stepF k p) γ := rfl
theorem runF_append (p : Nat × Nat) (γ₁ γ₂ : List StepKind) :
    runF p (γ₁ ++ γ₂) = runF (runF p γ₁) γ₂ := List.foldl_append

theorem runB_nil (p : Nat × Nat) : runB p List.nil = p := rfl
theorem runB_cons (p : Nat × Nat) (k : StepKind) (γ : List StepKind) :
    runB p (k :: γ) = stepB k (runB p γ) := rfl
theorem runB_append (p : Nat × Nat) (γ₁ γ₂ : List StepKind) :
    runB p (γ₁ ++ γ₂) = runB (runB p γ₂) γ₁ := List.foldr_append

theorem runBL_reverse (p : Nat × Nat) (γ : List StepKind) : runBL p γ.reverse = runB p γ := by
  induction γ generalizing p with
  | nil => rfl
  | cons k γ ih => simp [runBL, runB, List.foldl_append, ih]

theorem step_of_u_zero {z : SkywalkNat.State} (h : z.u = 0) : SkywalkNat.step z = z := by
  unfold SkywalkNat.step; rw [if_pos h]

theorem iter_of_u_zero {z : SkywalkNat.State} (h : z.u = 0) (k : Nat) :
    (SkywalkNat.step^[k] z).u = 0 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', step_of_u_zero ih]; exact ih

theorem stepB_step (z : SkywalkNat.State) (hu : 0 < z.u) (hvodd : z.v % 2 = 1) :
    stepB (stepKind z) ((SkywalkNat.step z).u, (SkywalkNat.step z).v) = (z.u, z.v) := by
  unfold stepKind SkywalkNat.step
  have hne : z.u ≠ 0 := by omega
  rw [if_neg hne]
  split_ifs with he hle
  · dsimp only [stepB]; apply Prod.ext <;> (dsimp; try omega)
  · dsimp only [stepB]; apply Prod.ext <;> (dsimp; try omega)
  · dsimp only [stepB]; apply Prod.ext <;> (dsimp; try omega)

theorem stepF_dot (k : StepKind) (C D u v : Nat) :
    (stepF k (C, D)).1 * u + (stepF k (C, D)).2 * v =
      C * (stepB k (u, v)).1 + D * (stepB k (u, v)).2 := by
  cases k <;> dsimp only [stepF, stepB] <;> ring

theorem runF_runB_dot (γ : List StepKind) (C D u v : Nat) :
    (runF (C, D) γ).1 * u + (runF (C, D) γ).2 * v =
      C * (runB (u, v) γ).1 + D * (runB (u, v) γ).2 := by
  induction γ generalizing C D with
  | nil => simp [runF, runB]
  | cons k γ ih =>
    rw [runF_cons, runB_cons]
    have h1 := ih (stepF k (C, D)).1 (stepF k (C, D)).2
    have h2 := stepF_dot k C D (runB (u, v) γ).1 (runB (u, v) γ).2
    simpa only [Prod.mk.eta] using h1.trans h2

theorem stepF_pos (k : StepKind) {C D : Nat} (hC : 0 < C) (hD : 0 < D) :
    0 < (stepF k (C, D)).1 ∧ 0 < (stepF k (C, D)).2 := by
  cases k <;> dsimp only [stepF] <;> omega

theorem runF_pos (γ : List StepKind) {C D : Nat} (hC : 0 < C) (hD : 0 < D) :
    0 < (runF (C, D) γ).1 ∧ 0 < (runF (C, D) γ).2 := by
  induction γ generalizing C D with
  | nil => exact ⟨hC, hD⟩
  | cons k γ ih => have h1 := stepF_pos k hC hD; exact ih h1.1 h1.2

theorem runF_mul (γ : List StepKind) (c A B : Nat) :
    runF (c * A, c * B) γ = (c * (runF (A, B) γ).1, c * (runF (A, B) γ).2) := by
  induction γ generalizing A B with
  | nil => rfl
  | cons k γ ih =>
    rw [runF_cons, runF_cons]
    cases k <;> dsimp only [stepF]
    · rw [show 2 * (c * A) = c * (2 * A) by ring]; exact ih (2 * A) B
    · rw [show 2 * (c * A) = c * (2 * A) by ring, show c * A + c * B = c * (A + B) by ring]
      exact ih (2 * A) (A + B)
    · rw [show 2 * (c * B) = c * (2 * B) by ring, show c * A + c * B = c * (A + B) by ring]
      exact ih (2 * B) (A + B)

theorem runF_mono_2 (γ : List StepKind) {C₁ C₂ D₁ D₂ : Nat} (hC : C₁ ≤ C₂) (hD : D₁ ≤ D₂) :
    (runF (C₁, D₁) γ).1 ≤ (runF (C₂, D₂) γ).1 ∧ (runF (C₁, D₁) γ).2 ≤ (runF (C₂, D₂) γ).2 := by
  induction γ generalizing C₁ C₂ D₁ D₂ with
  | nil => exact ⟨hC, hD⟩
  | cons k γ ih =>
    rw [runF_cons, runF_cons]
    cases k <;> dsimp only [stepF] <;> exact ih (by omega) (by omega)

theorem runF_max_le (γ : List StepKind) (C D : Nat) :
    max (runF (C, D) γ).1 (runF (C, D) γ).2 ≤ 2 ^ γ.length * max C D := by
  induction γ generalizing C D with
  | nil => simp [runF]
  | cons k γ ih =>
    rw [runF_cons, List.length_cons, pow_succ']
    have h1 := ih (stepF k (C, D)).1 (stepF k (C, D)).2
    have h2 : max (stepF k (C, D)).1 (stepF k (C, D)).2 ≤ 2 * max C D := by
      cases k <;> dsimp only [stepF] <;> omega
    exact h1.trans (by rw [show 2 * 2 ^ γ.length * max C D = 2 ^ γ.length * (2 * max C D) by ring]; exact Nat.mul_le_mul_left _ h2)

theorem stepB_pos (k : StepKind) {u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    0 < (stepB k (u, v)).1 ∧ 0 < (stepB k (u, v)).2 := by
  cases k <;> dsimp only [stepB] <;> omega

theorem runB_pos (γ : List StepKind) {u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    0 < (runB (u, v) γ).1 ∧ 0 < (runB (u, v) γ).2 := by
  induction γ with
  | nil => exact ⟨hu, hv⟩
  | cons k γ ih => exact stepB_pos k ih.1 ih.2

theorem runBL_pos (γ : List StepKind) {u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    0 < (runBL (u, v) γ).1 ∧ 0 < (runBL (u, v) γ).2 := by
  have h := runB_pos γ.reverse hu hv
  rwa [← runBL_reverse, List.reverse_reverse] at h

theorem stepF_coprime_even_odd (k : StepKind) {C D : Nat}
    (hc : C.Coprime D) (hCe : C % 2 = 0) (hDo : D % 2 = 1) :
    (stepF k (C, D)).1.Coprime (stepF k (C, D)).2 ∧
      (stepF k (C, D)).1 % 2 = 0 ∧ (stepF k (C, D)).2 % 2 = 1 := by
  cases k
  · refine ⟨?_, by dsimp [stepF]; omega, hDo⟩
    dsimp only [stepF]
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hDo)).mul_left hc
  · refine ⟨?_, by dsimp [stepF]; omega, by dsimp [stepF]; omega⟩
    dsimp only [stepF]
    have h1 : C.Coprime (C + D) := by
      change C.gcd (C + D) = 1; rw [add_comm C D, Nat.gcd_add_self_right]; exact hc
    have h2 : (2 : Nat).Coprime (C + D) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    exact h2.mul_left h1
  · refine ⟨?_, by dsimp [stepF]; omega, by dsimp [stepF]; omega⟩
    dsimp only [stepF]
    have h1 : D.Coprime (C + D) := by
      change D.gcd (C + D) = 1; rw [Nat.gcd_add_self_right, Nat.gcd_comm]; exact hc
    have h2 : (2 : Nat).Coprime (C + D) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    exact h2.mul_left h1

theorem runF_coprime_even_odd (γ : List StepKind) {C D : Nat}
    (hc : C.Coprime D) (hCe : C % 2 = 0) (hDo : D % 2 = 1) :
    (runF (C, D) γ).1.Coprime (runF (C, D) γ).2 ∧
      (runF (C, D) γ).1 % 2 = 0 ∧ (runF (C, D) γ).2 % 2 = 1 := by
  induction γ generalizing C D with
  | nil => exact ⟨hc, hCe, hDo⟩
  | cons k γ ih => have h1 := stepF_coprime_even_odd k hc hCe hDo; exact ih h1.1 h1.2.1 h1.2.2

theorem stepF_det (k : StepKind) (A B C D : Nat) :
    (((stepF k (A, B)).1 : ℤ) * (stepF k (C, D)).2 - ((stepF k (A, B)).2 : ℤ) * (stepF k (C, D)).1) =
      (if k = .O1 then -2 else 2) * ((A : ℤ) * D - (B : ℤ) * C) := by
  cases k <;> simp only [stepF, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, reduceCtorEq, ↓reduceIte] <;> ring

theorem runF_det_abs (γ : List StepKind) (A B C D : Nat) :
    ∃ sgn : Bool,
      (((runF (A, B) γ).1 : ℤ) * (runF (C, D) γ).2 - ((runF (A, B) γ).2 : ℤ) * (runF (C, D) γ).1) =
        (if sgn then (1 : ℤ) else -1) * (2 : ℤ) ^ γ.length * ((A : ℤ) * D - (B : ℤ) * C) := by
  induction γ generalizing A B C D with
  | nil => exact ⟨true, by simp [runF]⟩
  | cons k γ ih =>
    rw [runF_cons, runF_cons, List.length_cons, pow_succ']
    obtain ⟨sgn, hs⟩ := ih (stepF k (A, B)).1 (stepF k (A, B)).2 (stepF k (C, D)).1 (stepF k (C, D)).2
    have hd := stepF_det k A B C D
    simp only [Prod.mk.eta] at hs
    rw [hs, hd]
    cases k <;> cases sgn
    · exact ⟨false, by simp; ring⟩
    · exact ⟨true, by simp; ring⟩
    · exact ⟨false, by simp; ring⟩
    · exact ⟨true, by simp; ring⟩
    · exact ⟨true, by simp; ring⟩
    · exact ⟨false, by simp; ring⟩

def traceKinds (z : SkywalkNat.State) : Nat → List StepKind
  | 0 => []
  | n + 1 => stepKind z :: traceKinds (SkywalkNat.step z) n

theorem traceKinds_length (z : SkywalkNat.State) (n : Nat) : (traceKinds z n).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [traceKinds, ih]

theorem traceKinds_add (z : SkywalkNat.State) (a b : Nat) :
    traceKinds z (a + b) = traceKinds z a ++ traceKinds (SkywalkNat.step^[a] z) b := by
  induction a generalizing z with
  | zero => simp [traceKinds]
  | succ a ih =>
    rw [Nat.succ_add, traceKinds, traceKinds, List.cons_append, Function.iterate_succ_apply]
    exact congrArg (stepKind z :: ·) (ih (SkywalkNat.step z))

theorem runB_traceKinds (z : SkywalkNat.State) (n : Nat) (hv0 : 0 < z.v) (hvodd : z.v % 2 = 1)
    (halive : ∀ i < n, 0 < (SkywalkNat.step^[i] z).u) :
    runB ((SkywalkNat.step^[n] z).u, (SkywalkNat.step^[n] z).v) (traceKinds z n) = (z.u, z.v) := by
  induction n generalizing z with
  | zero => simp [traceKinds, runB]
  | succ n ih =>
    rw [traceKinds, runB_cons, Function.iterate_succ_apply]
    have hv1 := SkywalkNat.step_v_odd_pos z hv0 hvodd
    have hrec := ih (SkywalkNat.step z) hv1.1 hv1.2 (fun i hi => by
      simpa only [Function.iterate_succ_apply] using halive (i + 1) (by omega))
    rw [hrec]
    exact stepB_step z (halive 0 (by omega)) hvodd

theorem iter_alive_of_u_ne_zero (z : SkywalkNat.State) {n i : Nat} (hi : i ≤ n)
    (h : (SkywalkNat.step^[n] z).u ≠ 0) : 0 < (SkywalkNat.step^[i] z).u := by
  by_contra h0
  have hz : (SkywalkNat.step^[i] z).u = 0 := by omega
  have hrew : n = (n - i) + i := by omega
  rw [hrew, Function.iterate_add_apply] at h
  exact h (iter_of_u_zero hz (n - i))

/-! ### 2. Linear Diophantine solution counting (`linear_diophantine_card` & `linear_diophantine_bounded_card`) -/

theorem linear_diophantine_card (C D N : Nat) (hC : 0 < C) (hD : 0 < D) (hc : C.Coprime D) :
    ((Finset.Ioo 0 N).filter (fun v => ∃ u > 0, C * u + D * v = N)).card ≤ N / (C * D) + 1 := by
  set S := (Finset.Ioo 0 N).filter (fun v => ∃ u > 0, C * u + D * v = N)
  by_cases hne : S.Nonempty
  · let v0 := S.min' hne
    have hv0_mem : v0 ∈ S := Finset.min'_mem S hne
    obtain ⟨u0, _, heq0⟩ := (Finset.mem_filter.mp hv0_mem).2
    have hinj : Set.InjOn (fun v => (v - v0) / C) (S : Set Nat) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : v₁ ∈ S := Finset.mem_coe.mp hv₁
      have hv₂' : v₂ ∈ S := Finset.mem_coe.mp hv₂
      have hle₁ : v0 ≤ v₁ := Finset.min'_le S v₁ hv₁'
      have hle₂ : v0 ≤ v₂ := Finset.min'_le S v₂ hv₂'
      obtain ⟨u₁, _, heq₁⟩ := (Finset.mem_filter.mp hv₁').2
      obtain ⟨u₂, _, heq₂⟩ := (Finset.mem_filter.mp hv₂').2
      have hdvd₁ : C ∣ (v₁ - v0) := by
        have hm : (v₁ - v0) * D = (u0 - u₁) * C := by
          have : D * v0 ≤ D * v₁ := Nat.mul_le_mul_left D hle₁
          have : C * u₁ ≤ C * u0 := by omega
          have : u₁ ≤ u0 := Nat.le_of_mul_le_mul_left this hC
          zify [hle₁, this] at heq0 heq₁ ⊢; linarith
        exact hc.dvd_of_dvd_mul_right ⟨u0 - u₁, by linarith⟩
      have hdvd₂ : C ∣ (v₂ - v0) := by
        have hm : (v₂ - v0) * D = (u0 - u₂) * C := by
          have : D * v0 ≤ D * v₂ := Nat.mul_le_mul_left D hle₂
          have : C * u₂ ≤ C * u0 := by omega
          have : u₂ ≤ u0 := Nat.le_of_mul_le_mul_left this hC
          zify [hle₂, this] at heq0 heq₂ ⊢; linarith
        exact hc.dvd_of_dvd_mul_right ⟨u0 - u₂, by linarith⟩
      have h1 : C * ((v₁ - v0) / C) = v₁ - v0 := Nat.mul_div_cancel' hdvd₁
      have h2 : C * ((v₂ - v0) / C) = v₂ - v0 := Nat.mul_div_cancel' hdvd₂
      dsimp only at heq; rw [heq] at h1; omega
    have hmap : Set.MapsTo (fun v => (v - v0) / C) (S : Set Nat) (Finset.range (N / (C * D) + 1) : Set Nat) := by
      intro v hv
      have hv' : v ∈ S := Finset.mem_coe.mp hv
      rw [Finset.mem_coe, Finset.mem_range]
      obtain ⟨u, hu, heq⟩ := (Finset.mem_filter.mp hv').2
      have hmul : (v - v0) / C * (C * D) < N := by
        have h1 : (v - v0) / C * C ≤ v - v0 := Nat.div_mul_le_self (v - v0) C
        have h2 : (v - v0) / C * (C * D) = (v - v0) / C * C * D := by ring
        rw [h2]
        have h3 : (v - v0) / C * C * D ≤ (v - v0) * D := Nat.mul_le_mul_right D h1
        have h4 : (v - v0) * D ≤ v * D := Nat.mul_le_mul_right D (Nat.sub_le v v0)
        have h5 : C * u ≥ 1 := Nat.mul_pos hC hu
        nlinarith
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.mul_pos hC hD)).mpr hmul.le)
    have hc_le := Finset.card_le_card_of_injOn (fun v => (v - v0) / C) hmap hinj
    simpa only [Finset.card_range] using hc_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

theorem linear_diophantine_bounded_card (C D N B : Nat) (hC : 0 < C) (hD : 0 < D) (hc : C.Coprime D) :
    ((Finset.Ioo 0 N).filter (fun u => u < B ∧ ∃ v > 0, C * u + D * v = N)).card ≤ B / D + 1 := by
  set S := (Finset.Ioo 0 N).filter (fun u => u < B ∧ ∃ v > 0, C * u + D * v = N)
  by_cases hne : S.Nonempty
  · let u0 := S.min' hne
    have hu0_mem : u0 ∈ S := Finset.min'_mem S hne
    obtain ⟨_, v0, _, heq0⟩ := (Finset.mem_filter.mp hu0_mem).2
    have hinj : Set.InjOn (fun u => (u - u0) / D) (S : Set Nat) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ ∈ S := Finset.mem_coe.mp hu₁
      have hu₂' : u₂ ∈ S := Finset.mem_coe.mp hu₂
      have hle₁ : u0 ≤ u₁ := Finset.min'_le S u₁ hu₁'
      have hle₂ : u0 ≤ u₂ := Finset.min'_le S u₂ hu₂'
      obtain ⟨_, v₁, _, heq₁⟩ := (Finset.mem_filter.mp hu₁').2
      obtain ⟨_, v₂, _, heq₂⟩ := (Finset.mem_filter.mp hu₂').2
      have hdvd₁ : D ∣ (u₁ - u0) := by
        have hm : (u₁ - u0) * C = (v0 - v₁) * D := by
          have : C * u0 ≤ C * u₁ := Nat.mul_le_mul_left C hle₁
          have : D * v₁ ≤ D * v0 := by omega
          have : v₁ ≤ v0 := Nat.le_of_mul_le_mul_left this hD
          zify [hle₁, this] at heq0 heq₁ ⊢; linarith
        exact hc.symm.dvd_of_dvd_mul_right ⟨v0 - v₁, by linarith⟩
      have hdvd₂ : D ∣ (u₂ - u0) := by
        have hm : (u₂ - u0) * C = (v0 - v₂) * D := by
          have : C * u0 ≤ C * u₂ := Nat.mul_le_mul_left C hle₂
          have : D * v₂ ≤ D * v0 := by omega
          have : v₂ ≤ v0 := Nat.le_of_mul_le_mul_left this hD
          zify [hle₂, this] at heq0 heq₂ ⊢; linarith
        exact hc.symm.dvd_of_dvd_mul_right ⟨v0 - v₂, by linarith⟩
      have h1 : D * ((u₁ - u0) / D) = u₁ - u0 := Nat.mul_div_cancel' hdvd₁
      have h2 : D * ((u₂ - u0) / D) = u₂ - u0 := Nat.mul_div_cancel' hdvd₂
      dsimp only at heq; rw [heq] at h1; omega
    have hmap : Set.MapsTo (fun u => (u - u0) / D) (S : Set Nat) (Finset.range (B / D + 1) : Set Nat) := by
      intro u hu
      have hu' : u ∈ S := Finset.mem_coe.mp hu
      rw [Finset.mem_coe, Finset.mem_range]
      have huB : u < B := (Finset.mem_filter.mp hu').2.1
      have hmul : (u - u0) / D * D < B :=
        (Nat.div_mul_le_self (u - u0) D).trans_lt ((Nat.sub_le u u0).trans_lt huB)
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hD).mpr hmul.le)
    have hc_le := Finset.card_le_card_of_injOn (fun u => (u - u0) / D) hmap hinj
    simpa only [Finset.card_range] using hc_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-! ### 3. Path-list enumeration, exact `EO0` odd-number bijection, and martingales -/

def pathsOf (alphabet : List StepKind) : Nat → List (List StepKind)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap (fun k => (pathsOf alphabet n).map (k :: ·))

theorem pathsOf_length (alphabet : List StepKind) (n : Nat) :
    (pathsOf alphabet n).length = alphabet.length ^ n := by
  induction n with
  | zero => simp [pathsOf]
  | succ n ih =>
    simp only [pathsOf, List.length_flatMap, List.map_map, Function.comp_def, List.length_map, ih,
      List.map_const', List.sum_replicate, smul_eq_mul, pow_succ']

theorem mem_pathsOf {alphabet : List StepKind} {n : Nat} {γ : List StepKind} :
    γ ∈ pathsOf alphabet n ↔ γ.length = n ∧ ∀ k ∈ γ, k ∈ alphabet := by
  induction n generalizing γ with
  | zero =>
    simp only [pathsOf, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ n ih =>
    simp only [pathsOf, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨k, hk, γ', hγ', rfl⟩
      obtain ⟨hl, hm⟩ := ih.mp hγ'
      refine ⟨by simp [hl], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hk
      · exact hm x hx
    · rintro ⟨hl, hm⟩
      cases γ with
      | nil => simp at hl
      | cons k γ' =>
        refine ⟨k, hm k List.mem_cons_self, γ', ih.mpr ⟨by simpa using hl, fun x hx => hm x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

theorem mem_pathsOf_all {n : Nat} {γ : List StepKind} (hl : γ.length = n) :
    γ ∈ pathsOf allKinds n :=
  mem_pathsOf.mpr ⟨hl, fun k _ => by cases k <;> decide⟩

theorem list_sum_flatMap_real {α β : Type} (xs : List α) (g : α → List β) (f : β → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun x => ((g x).map f).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem list_sum_map_le {α : Type} (xs : List α) (f g : α → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem list_sum_mul_left {α : Type} (xs : List α) (c : ℝ) (f : α → ℝ) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

theorem list_sum_add_real {α : Type} (xs : List α) (f g : α → ℝ) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih]; ring

theorem finset_sum_range_two_mul (n : Nat) (f : Nat → ℝ) :
    ∑ k ∈ Finset.range (2 * n), f k =
      (∑ j ∈ Finset.range n, f (2 * j)) + (∑ j ∈ Finset.range n, f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem pathsOf_eo0Kinds_succ (n : Nat) (f : List StepKind → ℝ) :
    ((pathsOf eo0Kinds (n + 1)).map f).sum =
      ((pathsOf eo0Kinds n).map (fun γ => f (.E :: γ))).sum +
      ((pathsOf eo0Kinds n).map (fun γ => f (.O0 :: γ))).sum := by
  rw [pathsOf, list_sum_flatMap_real]
  simp only [List.map_map, Function.comp_def]
  change (([StepKind.E, StepKind.O0] : List StepKind).map (fun k => ((pathsOf eo0Kinds n).map (fun γ => f (k :: γ))).sum)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem pathsOf_allKinds_succ (n : Nat) (f : List StepKind → ℝ) :
    ((pathsOf allKinds (n + 1)).map f).sum =
      ((pathsOf allKinds n).map (fun γ => f (.E :: γ))).sum +
      (((pathsOf allKinds n).map (fun γ => f (.O0 :: γ))).sum +
       ((pathsOf allKinds n).map (fun γ => f (.O1 :: γ))).sum) := by
  rw [pathsOf, list_sum_flatMap_real]
  simp only [List.map_map, Function.comp_def]
  change (([StepKind.E, StepKind.O0, StepKind.O1] : List StepKind).map (fun k => ((pathsOf allKinds n).map (fun γ => f (k :: γ))).sum)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem eo0_sum_eq_aux (n a b : Nat) (g : Nat → ℝ) :
    ((pathsOf eo0Kinds n).map (fun γ => g (runF (2 ^ a, b) γ).2)).sum =
      ∑ j ∈ Finset.range (2 ^ n), g (b + 2 ^ a * j) := by
  induction n generalizing a b with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf_eo0Kinds_succ]
    simp only [runF_cons, stepF]
    rw [show 2 * 2 ^ a = 2 ^ (a + 1) by rw [pow_succ'], ih (a + 1) b, ih (a + 1) (2 ^ a + b)]
    rw [pow_succ' 2 n, finset_sum_range_two_mul]
    congr 1
    · apply Finset.sum_congr rfl; intro j _; congr 1; rw [pow_succ']; ring
    · apply Finset.sum_congr rfl; intro j _; congr 1; rw [pow_succ']; ring

theorem eo0_sum_eq (n : Nat) (g : Nat → ℝ) :
    ((pathsOf eo0Kinds n).map (fun γ => g (runF (2, 1) γ).2)).sum =
      ∑ j ∈ Finset.range (2 ^ n), g (2 * j + 1) := by
  simpa only [pow_one, add_comm 1 (2 * _)] using eo0_sum_eq_aux n 1 1 g

theorem sum_pathsAll_F (Φ : ℝ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcontract : ∀ C D : ℝ, 0 < C → 0 < D → Φ (2 * C) D + Φ (2 * C) (C + D) + Φ (2 * D) (C + D) ≤ ρ * Φ C D)
    (n C D : Nat) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => Φ (runF (C, D) γ).1 (runF (C, D) γ).2)).sum ≤
      Φ C D * ρ ^ n := by
  induction n generalizing C D with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf, list_sum_flatMap_real]
    simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.map_map, Function.comp_def, runF_cons, stepF]
    have hE := ih (2 * C) D (by omega) hD
    have hO0 := ih (2 * C) (C + D) (by omega) (by omega)
    have hO1 := ih (2 * D) (C + D) (by omega) (by omega)
    have hc := hcontract (C : ℝ) (D : ℝ) (by exact_mod_cast hC) (by exact_mod_cast hD)
    have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg hρ n)
    have hsum : Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ n +
        (Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n +
         Φ ((2 * D : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n) =
        (Φ (2 * (C : ℝ)) (D : ℝ) + Φ (2 * (C : ℝ)) ((C : ℝ) + (D : ℝ)) +
         Φ (2 * (D : ℝ)) ((C : ℝ) + (D : ℝ))) * ρ ^ n := by push_cast; ring
    calc _ ≤ Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ n +
              (Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n +
               Φ ((2 * D : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n) :=
            add_le_add hE (add_le_add hO0 hO1)
      _ = _ := hsum
      _ ≤ (ρ * Φ C D) * ρ ^ n := hmul
      _ = Φ C D * ρ ^ (n + 1) := by rw [pow_succ']; ring

theorem sum_pathsEO0_F (Φ : ℝ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcontract : ∀ C D : ℝ, 0 < D → D ≤ C → Φ (2 * C) D + Φ (2 * C) (C + D) ≤ ρ * Φ C D)
    (n C D : Nat) (hD : 0 < D) (hCD : D ≤ C) :
    ((pathsOf eo0Kinds n).map (fun γ => Φ (runF (C, D) γ).1 (runF (C, D) γ).2)).sum ≤
      Φ C D * ρ ^ n := by
  induction n generalizing C D with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf_eo0Kinds_succ]
    simp only [runF_cons, stepF]
    have hE := ih (2 * C) D hD (by omega)
    have hO0 := ih (2 * C) (C + D) (by omega) (by omega)
    have hc := hcontract (C : ℝ) (D : ℝ) (by exact_mod_cast hD) (by exact_mod_cast hCD)
    have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg hρ n)
    have hsum : Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ n +
        Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n =
        (Φ (2 * (C : ℝ)) (D : ℝ) + Φ (2 * (C : ℝ)) ((C : ℝ) + (D : ℝ))) * ρ ^ n := by push_cast; ring
    calc _ ≤ Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ n +
              Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n := add_le_add hE hO0
      _ = _ := hsum
      _ ≤ (ρ * Φ C D) * ρ ^ n := hmul
      _ = Φ C D * ρ ^ (n + 1) := by rw [pow_succ']; ring

theorem sum_pathsAll_B (Ψ : ℝ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcontract : ∀ u v : ℝ, 0 < u → 0 < v → Ψ (2 * u) v + Ψ (2 * u + v) v + Ψ v (2 * u + v) ≤ ρ * Ψ u v)
    (n u v : Nat) (hu : 0 < u) (hv : 0 < v) :
    ((pathsOf allKinds n).map (fun γ => Ψ (runBL (u, v) γ).1 (runBL (u, v) γ).2)).sum ≤
      Ψ u v * ρ ^ n := by
  induction n generalizing u v with
  | zero => simp [pathsOf, runBL]
  | succ n ih =>
    rw [pathsOf, list_sum_flatMap_real]
    simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.map_map, Function.comp_def, runBL, List.foldl_cons, stepB]
    have hE := ih (2 * u) v (by omega) hv
    have hO0 := ih (2 * u + v) v (by omega) hv
    have hO1 := ih v (2 * u + v) hv (by omega)
    have hc := hcontract (u : ℝ) (v : ℝ) (by exact_mod_cast hu) (by exact_mod_cast hv)
    have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg hρ n)
    have hsum : Ψ ((2 * u : Nat) : ℝ) (v : ℝ) * ρ ^ n +
        (Ψ ((2 * u + v : Nat) : ℝ) (v : ℝ) * ρ ^ n +
         Ψ (v : ℝ) ((2 * u + v : Nat) : ℝ) * ρ ^ n) =
        (Ψ (2 * (u : ℝ)) (v : ℝ) + Ψ (2 * (u : ℝ) + (v : ℝ)) (v : ℝ) +
         Ψ (v : ℝ) (2 * (u : ℝ) + (v : ℝ))) * ρ ^ n := by push_cast; ring
    calc _ ≤ Ψ ((2 * u : Nat) : ℝ) (v : ℝ) * ρ ^ n +
              (Ψ ((2 * u + v : Nat) : ℝ) (v : ℝ) * ρ ^ n +
               Ψ (v : ℝ) ((2 * u + v : Nat) : ℝ) * ρ ^ n) := add_le_add hE (add_le_add hO0 hO1)
      _ = _ := hsum
      _ ≤ (ρ * Ψ u v) * ρ ^ n := hmul
      _ = Ψ u v * ρ ^ (n + 1) := by rw [pow_succ']; ring

theorem sum_pathsAll_invProd (n C D : Nat) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => 1 / (((runF (C, D) γ).1 : ℝ) * ((runF (C, D) γ).2 : ℝ)))).sum =
      1 / ((C : ℝ) * (D : ℝ)) := by
  induction n generalizing C D with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf_allKinds_succ]
    simp only [runF_cons, stepF]
    rw [ih (2 * C) D (by omega) hD, ih (2 * C) (C + D) (by omega) (by omega), ih (2 * D) (C + D) (by omega) (by omega)]
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    push_cast
    field_simp [hCR.ne', hDR.ne', (show (0 : ℝ) < C + D by positivity).ne']
    ring

theorem sum_pathsAll_invDSq (n C D : Nat) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => 1 / ((runF (C, D) γ).2 : ℝ) ^ 2)).sum ≤
      1 / (D : ℝ) ^ 2 + (n : ℝ) / (2 * (C : ℝ) * (D : ℝ)) := by
  induction n generalizing C D with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf_allKinds_succ]
    simp only [runF_cons, stepF]
    have hE := ih (2 * C) D (by omega) hD
    have hO0 := ih (2 * C) (C + D) (by omega) (by omega)
    have hO1 := ih (2 * D) (C + D) (by omega) (by omega)
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have h4 : 2 / ((C : ℝ) + D) ^ 2 ≤ 1 / (2 * (C : ℝ) * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((C : ℝ) - D)]
    have halg : (n : ℝ) / (2 * (2 * (C : ℝ)) * D) + (n : ℝ) / (2 * (2 * (C : ℝ)) * ((C : ℝ) + D)) +
        (n : ℝ) / (2 * (2 * (D : ℝ)) * ((C : ℝ) + D)) = (n : ℝ) / (2 * (C : ℝ) * D) := by
      field_simp [hCR.ne', hDR.ne', (show (0 : ℝ) < C + D by positivity).ne']; ring
    have hadd := add_le_add hE (add_le_add hO0 hO1)
    push_cast at hadd ⊢
    linarith [show 1 / (D : ℝ) ^ 2 + 1 / ((C : ℝ) + D) ^ 2 + 1 / ((C : ℝ) + D) ^ 2 =
        1 / (D : ℝ) ^ 2 + 2 / ((C : ℝ) + D) ^ 2 by ring,
      show 1 / (2 * (C : ℝ) * D) + (n : ℝ) / (2 * (C : ℝ) * D) = ((n : ℝ) + 1) / (2 * (C : ℝ) * D) by ring]

theorem sum_pathsAll_invCSq_aux (n C D : Nat) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => 1 / ((runF (C, D) γ).1 : ℝ) ^ 2)).sum ≤
      (1 / 2 : ℝ) ^ n / (C : ℝ) ^ 2 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) / (D : ℝ) ^ 2 +
        (n : ℝ) / (4 * (C : ℝ) * (D : ℝ)) := by
  induction n generalizing C D with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf_allKinds_succ]
    simp only [runF_cons, stepF]
    have hE := ih (2 * C) D (by omega) hD
    have hO0 := ih (2 * C) (C + D) (by omega) (by omega)
    have hO1 := ih (2 * D) (C + D) (by omega) (by omega)
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have h2 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ n := by
      have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h4 : 2 / ((C : ℝ) + D) ^ 2 ≤ 1 / (2 * (C : ℝ) * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((C : ℝ) - D)]
    have hDterm : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) * (2 / ((C : ℝ) + D) ^ 2) ≤ 1 / (4 * (C : ℝ) * D) := by
      have h1 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (1 / 2) * (1 - (1 / 2) ^ n))
      have h2' : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) * (1 / (2 * (C : ℝ) * D)) ≤
          (1 / 2 : ℝ) * 1 * (1 / (2 * (C : ℝ) * D)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith
      exact h1.trans (h2'.trans_eq (by ring))
    have hCD_alg : (n : ℝ) / (4 * (2 * (C : ℝ)) * D) + (n : ℝ) / (4 * (2 * (C : ℝ)) * ((C : ℝ) + D)) +
        (n : ℝ) / (4 * (2 * (D : ℝ)) * ((C : ℝ) + D)) = (n : ℝ) / (4 * (C : ℝ) * D) := by
      field_simp [hCR.ne', hDR.ne', (show (0 : ℝ) < C + D by positivity).ne']; ring
    have hC_alg : (1 / 2 : ℝ) ^ n / (2 * (C : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ n / (2 * (C : ℝ)) ^ 2 =
        (1 / 2 : ℝ) ^ (n + 1) / (C : ℝ) ^ 2 := by rw [pow_succ']; ring
    have hD_alg : (1 / 2 : ℝ) ^ n / (2 * (D : ℝ)) ^ 2 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) / (D : ℝ) ^ 2 =
        (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (n + 1)) / (D : ℝ) ^ 2 := by rw [pow_succ']; ring
    have hadd := add_le_add hE (add_le_add hO0 hO1)
    push_cast at hadd ⊢
    have hrew : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) / ((C : ℝ) + D) ^ 2 +
        (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) / ((C : ℝ) + D) ^ 2 =
        (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) * (2 / ((C : ℝ) + D) ^ 2) := by ring
    linarith [show 1 / (4 * (C : ℝ) * D) + (n : ℝ) / (4 * (C : ℝ) * D) = ((n : ℝ) + 1) / (4 * (C : ℝ) * D) by ring]

theorem sum_pathsAll_invCSq (n C D : Nat) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => 1 / ((runF (C, D) γ).1 : ℝ) ^ 2)).sum ≤
      1 / (C : ℝ) ^ 2 + 1 / (2 * (D : ℝ) ^ 2) + (n : ℝ) / (4 * (C : ℝ) * (D : ℝ)) := by
  have h1 := sum_pathsAll_invCSq_aux n C D hC hD
  have hp1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hA : (1 / 2 : ℝ) ^ n / (C : ℝ) ^ 2 ≤ 1 / (C : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hp1 (by positivity)
  have hB : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) / (D : ℝ) ^ 2 ≤ 1 / (2 * (D : ℝ) ^ 2) := by
    have : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) ≤ 1 / 2 := by linarith
    exact (div_le_div_of_nonneg_right this (by positivity)).trans_eq (by ring)
  linarith

/-! ### 4. Wave 11 manifest-positive `Q_F`/`Q_B` degree-8 potentials (`phiF3,4,5,7,9`, `psiB6,7,9`) -/

def Q_F (C D : ℝ) : ℝ := D ^ 2 + 10 * C * D + C ^ 2
def Q_B (u v : ℝ) : ℝ := v ^ 2 + 20 * u * v + 2 * u ^ 2

def P_F3 (C D : ℝ) : ℝ :=
  10000002 * D ^ 24 + 709936284 * C * D ^ 23 + 11608659585 * C ^ 2 * D ^ 22 + 102878767730 * C ^ 3 * D ^ 21 +
  904482393138 * C ^ 4 * D ^ 20 + 2147444992895 * C ^ 5 * D ^ 19 + 19674354990079 * C ^ 6 * D ^ 18 + 11941535164034 * C ^ 7 * D ^ 17 +
  146273280515835 * C ^ 8 * D ^ 16 + 38656657933421 * C ^ 9 * D ^ 15 + 448047439935473 * C ^ 10 * D ^ 14 + 76693192378314 * C ^ 11 * D ^ 13 +
  637911272541317 * C ^ 12 * D ^ 12 + 148365676901394 * C ^ 13 * D ^ 11 + 342583527958646 * C ^ 14 * D ^ 10 + 197785957965933 * C ^ 15 * D ^ 9 +
  46526401430382 * C ^ 16 * D ^ 8 + 74020233927274 * C ^ 17 * D ^ 7 + 3452680345269 * C ^ 18 * D ^ 6 + 7133020457109 * C ^ 19 * D ^ 5 +
  524666877280 * C ^ 20 * D ^ 4 + 193270682832 * C ^ 21 * D ^ 3 + 13387324720 * C ^ 22 * D ^ 2 + 1101739109 * C ^ 23 * D +
  18882180 * C ^ 24

def phiF3 (C D : ℝ) : ℝ :=
  P_F3 C D / (10000000 * C ^ 2 * D ^ 2 * (C + D) ^ 21 * Q_F C D)

def rhoF3 : ℝ := 6324 / 10000
def rhoEO3 : ℝ := 51017 / 100000

theorem phiF3_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF3 C D := by
  unfold phiF3 P_F3 Q_F; positivity

theorem phiF3_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (C + D) / (C ^ 2 * D ^ 2) ≤ phiF3 C D := by
  unfold phiF3
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * (C + D) ^ 21 * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hid : P_F3 C D * (C ^ 2 * D ^ 2) - (C + D) * (10000000 * C ^ 2 * D ^ 2 * (C + D) ^ 21 * Q_F C D) =
      (C ^ 2 * D ^ 2) * (
      2 * D ^ 24 + 389936284 * C * D ^ 23 + 7088659585 * C ^ 2 * D ^ 22 +
      64158767730 * C ^ 3 * D ^ 21 + 675022393138 * C ^ 4 * D ^ 20 +
      1137204992895 * C ^ 5 * D ^ 19 + 16221674990079 * C ^ 6 * D ^ 18 +
      2511455164034 * C ^ 7 * D ^ 17 + 125275050515835 * C ^ 8 * D ^ 16 +
      17933421 * C ^ 9 * D ^ 15 + 388641279935473 * C ^ 10 * D ^ 14 +
      72378314 * C ^ 11 * D ^ 13 + 554435152541317 * C ^ 12 * D ^ 12 +
      71672556901394 * C ^ 13 * D ^ 11 + 283177367958646 * C ^ 14 * D ^ 10 +
      159129317965933 * C ^ 15 * D ^ 9 + 25528171430382 * C ^ 16 * D ^ 8 +
      64590153927274 * C ^ 17 * D ^ 7 + 345269 * C ^ 18 * D ^ 6 +
      6122780457109 * C ^ 19 * D ^ 5 + 295206877280 * C ^ 20 * D ^ 4 +
      154550682832 * C ^ 21 * D ^ 3 + 8867324720 * C ^ 22 * D ^ 2 + 781739109 * C ^ 23 * D +
      8882180 * C ^ 24) := by
    unfold P_F3 Q_F; ring
  have hnn : 0 ≤ P_F3 C D * (C ^ 2 * D ^ 2) - (C + D) * (10000000 * C ^ 2 * D ^ 2 * (C + D) ^ 21 * Q_F C D) := by
    rw [hid]; positivity
  linarith

theorem phiF3_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF3 (2 * C) D + phiF3 (2 * C) (C + D) + phiF3 (2 * D) (C + D) ≤ rhoF3 * phiF3 C D := by
  unfold phiF3 rhoF3
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  set M := 10000 * 10000000 * 4 * C ^ 2 * D ^ 2 * (C + D) ^ 45 * (2 * C + D) ^ 21 * (3 * C + D) ^ 21 * (C + 3 * D) ^ 21 *
      Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((6324 / 10000 : ℝ) * (P_F3 C D / (10000000 * C ^ 2 * D ^ 2 * (C + D) ^ 21 * Q_F C D)) -
      (P_F3 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * (2 * C + D) ^ 21 * Q_F (2 * C) D) +
       P_F3 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * (3 * C + D) ^ 21 * Q_F (2 * C) (C + D)) +
       P_F3 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * (C + 3 * D) ^ 21 * Q_F (2 * D) (C + D)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((6324 / 10000 : ℝ) * (P_F3 C D / (10000000 * C ^ 2 * D ^ 2 * (C + D) ^ 21 * Q_F C D)) -
      (P_F3 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * (2 * C + D) ^ 21 * Q_F (2 * C) D) +
       P_F3 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * (3 * C + D) ^ 21 * Q_F (2 * C) (C + D)) +
       P_F3 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * (C + 3 * D) ^ 21 * Q_F (2 * D) (C + D)))) =
      (C + D) ^ 24 * (
        6324 * 4 * (2 * C + D) ^ 21 * (3 * C + D) ^ 21 * (C + 3 * D) ^ 21 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F3 C D
        - 10000 * ((C + D) ^ 21 * (3 * C + D) ^ 21 * (C + 3 * D) ^ 21 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F3 (2 * C) D
                + (C + D) ^ 19 * D ^ 2 * (2 * C + D) ^ 21 * (C + 3 * D) ^ 21 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * P_F3 (2 * C) (C + D)
                + (C + D) ^ 19 * C ^ 2 * (2 * C + D) ^ 21 * (3 * C + D) ^ 21 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F3 (2 * D) (C + D))) := by
    dsimp only [M]
    generalize Q_F C D = q0 at hQ0 ⊢
    generalize Q_F (2 * C) D = qe at hQE ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 ⊢
    generalize Q_F (2 * D) (C + D) = qo1 at hQO1 ⊢
    field_simp
    ring
  rw [hclear]
  have hid : (C + D) ^ 24 * (
        6324 * 4 * (2 * C + D) ^ 21 * (3 * C + D) ^ 21 * (C + 3 * D) ^ 21 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F3 C D
        - 10000 * ((C + D) ^ 21 * (3 * C + D) ^ 21 * (C + 3 * D) ^ 21 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F3 (2 * C) D
                + (C + D) ^ 19 * D ^ 2 * (2 * C + D) ^ 21 * (C + 3 * D) ^ 21 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * P_F3 (2 * C) (C + D)
                + (C + D) ^ 19 * C ^ 2 * (2 * C + D) ^ 21 * (3 * C + D) ^ 21 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F3 (2 * D) (C + D))) =
      13849510410673528154400 * D ^ 117 + 1395041039074175841883872 * C * D ^ 116 +
      54462872645149281388780016 * C ^ 2 * D ^ 115 +
      972594037187889461802568864 * C ^ 3 * D ^ 114 +
      5423801052480477501935419664 * C ^ 4 * D ^ 113 +
      10006918556981262338189680 * C ^ 5 * D ^ 112 +
      4732496430697166946888963414464 * C ^ 6 * D ^ 111 +
      214153603493541393130109716167152 * C ^ 7 * D ^ 110 +
      4774179978515189975748362649192688 * C ^ 8 * D ^ 109 +
      68498195157902205011223789239171072 * C ^ 9 * D ^ 108 +
      677062458729032054578621172612298512 * C ^ 10 * D ^ 107 +
      4500779531220829660865140518642699904 * C ^ 11 * D ^ 106 +
      16622805237404272920469306876895908544 * C ^ 12 * D ^ 105 +
      159235425971213519476009344501542224 * C ^ 13 * D ^ 104 +
      1753393392617396518797841067927198128 * C ^ 14 * D ^ 103 +
      9100798585462754263307763865713665790816 * C ^ 15 * D ^ 102 +
      171727289894068610530916974938830185575776 * C ^ 16 * D ^ 101 +
      1926584554877625635597822727506610332285808 * C ^ 17 * D ^ 100 +
      16163590944109356805176789277132386110737056 * C ^ 18 * D ^ 99 +
      109946052962480539172884924647979809298585440 * C ^ 19 * D ^ 98 +
      627741901913902318197716705665074104164319632 * C ^ 20 * D ^ 97 +
      3032495634439974069445172330701263842511998048 * C ^ 21 * D ^ 96 +
      12150265504108425351528039021099396342701698640 * C ^ 22 * D ^ 95 +
      37708898839623379667931867584012898141437722656 * C ^ 23 * D ^ 94 +
      73095562769914880265792849943867375607313419376 * C ^ 24 * D ^ 93 +
      6162326365220218821518372334183362738437967360 * C ^ 25 * D ^ 92 +
      31572196075975687231873972137571352035558037792 * C ^ 26 * D ^ 91 +
      8799856378972612853658035345695457922678098652432 * C ^ 27 * D ^ 90 +
      109306667349864231711538814179839267895047165240320 * C ^ 28 * D ^ 89 +
      836562959764946627364445807390889191683749379043088 * C ^ 29 * D ^ 88 +
      4884048021237397257342178096231847591143001798593408 * C ^ 30 * D ^ 87 +
      23380642158858211518987131743663613071831368587471680 * C ^ 31 * D ^ 86 +
      94673472368030723260054685715623728646839774024608832 * C ^ 32 * D ^ 85 +
      328414848809766504672088557535175919795467840616584320 * C ^ 33 * D ^ 84 +
      976768643669067490827264465392389383856126007683249568 * C ^ 34 * D ^ 83 +
      2463114723635476049459504235291921038180161038419418816 * C ^ 35 * D ^ 82 +
      5112133358896310798485708531855262899969050455988407584 * C ^ 36 * D ^ 81 +
      8133927650533338889455526300094790370201620453491658016 * C ^ 37 * D ^ 80 +
      8031104462569924110178293482881572530278821334012344000 * C ^ 38 * D ^ 79 +
      459403261697880642294299459254247121337543225809262112 * C ^ 39 * D ^ 78 +
      1139934735178891644059904756210442291904940365807817440 * C ^ 40 * D ^ 77 +
      124278594871645380315275297835981502583009697108373107584 * C ^ 41 * D ^ 76 +
      783760419381263610982471516523167514916913042073812146272 * C ^ 42 * D ^ 75 +
      3078353571756771333852690083154161890933251474907461033920 * C ^ 43 * D ^ 74 +
      9317676474692941959880622666660324900949212232593196695680 * C ^ 44 * D ^ 73 +
      23373855985355146400674431439417800661112692825817318637856 * C ^ 45 * D ^ 72 +
      50154047352726736955902127896347554339574323347943525511584 * C ^ 46 * D ^ 71 +
      93296387191744370654805442299088942441698265543186654495168 * C ^ 47 * D ^ 70 +
      150785319734812934237749652105129428543699463147951575020224 * C ^ 48 * D ^ 69 +
      210038614615461079879844719908598938776907034521543863134496 * C ^ 49 * D ^ 68 +
      246689674232843895288882859526188108696508035344834746678528 * C ^ 50 * D ^ 67 +
      232724407286038393393888865919404121098602028458818154419264 * C ^ 51 * D ^ 66 +
      156760241253614685533301837444599696881680798557096191300768 * C ^ 52 * D ^ 65 +
      50547626167238798491343851635147164540580729406082998429696 * C ^ 53 * D ^ 64 +
      4627227573065385177935614494199601837907339860454839277408 * C ^ 54 * D ^ 63 +
      151557665906269315315288323363722785920159654188136204375424 * C ^ 55 * D ^ 62 +
      606813791873705157345439886907868771206364244567755688935264 * C ^ 56 * D ^ 61 +
      1385640274373647020703718403790581282878549614922587944185984 * C ^ 57 * D ^ 60 +
      2343312468914316441423287845653603773620447635838274043631232 * C ^ 58 * D ^ 59 +
      3191206254105878571054620785353347142044110892872732589866848 * C ^ 59 * D ^ 58 +
      3606388267601478925170295591492275383737695791125763153078528 * C ^ 60 * D ^ 57 +
      3391442296741227241751710206804691207542928432841142115696672 * C ^ 61 * D ^ 56 +
      2594777140053161479696648090497022189726588296691722066940480 * C ^ 62 * D ^ 55 +
      1510191215338845766259365255386002615804191321758606333807744 * C ^ 63 * D ^ 54 +
      542586272308655524002780933174615523410599393256328876722592 * C ^ 64 * D ^ 53 +
      11942465106760130831089383427711283207213816220726812483104 * C ^ 65 * D ^ 52 +
      8979850588956996874247347468569033468840947526343935526640 * C ^ 66 * D ^ 51 +
      381885750718638341789744049221296182199236198215610737692320 * C ^ 67 * D ^ 50 +
      848695723036821420213661792611166711298371878956402875104208 * C ^ 68 * D ^ 49 +
      1155668315333333766724911123614738581723414142723228325093360 * C ^ 69 * D ^ 48 +
      1187461132863024794531314256460260491313754286573042771998464 * C ^ 70 * D ^ 47 +
      981224227743150537067902663569466594845964551594260058579056 * C ^ 71 * D ^ 46 +
      662502073443837599519092598576569644669526721456871231894064 * C ^ 72 * D ^ 45 +
      359569463929984475624841905244327792208345212959744763605120 * C ^ 73 * D ^ 44 +
      147123020229762147599242411528671139319764114735799306841616 * C ^ 74 * D ^ 43 +
      36797318984102624613062578448475059470938120588882112083264 * C ^ 75 * D ^ 42 +
      380305833430892934871737696845614339573156060388633140928 * C ^ 76 * D ^ 41 +
      204702848664034962304279956892052821254987315903979407760 * C ^ 77 * D ^ 40 +
      8759214345365453884337089786065464715320731398637478947888 * C ^ 78 * D ^ 39 +
      13579149821321607613861061726517930032513862908040290826208 * C ^ 79 * D ^ 38 +
      12908545011982754456244685309817825149072062623407801922016 * C ^ 80 * D ^ 37 +
      9324526087349256494298613010073124307278647678368182688752 * C ^ 81 * D ^ 36 +
      5492533508539795897572290178669204765985506889129726955488 * C ^ 82 * D ^ 35 +
      2712329796311457537955171816285366835690826936798322480736 * C ^ 83 * D ^ 34 +
      1130871904445314100850378477947716493737506685516325523408 * C ^ 84 * D ^ 33 +
      394615024281087274787447803219422698320934592133523754272 * C ^ 85 * D ^ 32 +
      111897130791318352963042874496173378359015435186610496208 * C ^ 86 * D ^ 31 +
      23973794713086817990206377580512215626917284589478515168 * C ^ 87 * D ^ 30 +
      3115534746472453705765278122488673660443500048191911472 * C ^ 88 * D ^ 29 +
      4585153182620208294460098010769992063166338344516992 * C ^ 89 * D ^ 28 +
      1576187592286324938919882667899755378529495015613152 * C ^ 90 * D ^ 27 +
      102236454397320562147128693498641686908227382930896912 * C ^ 91 * D ^ 26 +
      79828114063952438906449014358802336601195951155753216 * C ^ 92 * D ^ 25 +
      37278091482711896419188140499419890246152682052509904 * C ^ 93 * D ^ 24 +
      12867890745909318237350588381335718341976824393784000 * C ^ 94 * D ^ 23 +
      3494839366094785278598041576799937718279047717839680 * C ^ 95 * D ^ 22 +
      757117784140160945197890766939004341469155619403520 * C ^ 96 * D ^ 21 +
      128344347136443648094371036511961998476144727318016 * C ^ 97 * D ^ 20 +
      15901134805296783867774526376675347361213187359232 * C ^ 98 * D ^ 19 +
      1156565207511810572488275173978016608060292873216 * C ^ 99 * D ^ 18 +
      318938364718292490927978037292642266239737856 * C ^ 100 * D ^ 17 +
      39611372317036130849600527358862769603600384 * C ^ 101 * D ^ 16 +
      5450098222349790132253938901116968109114482688 * C ^ 102 * D ^ 15 +
      2060211891477387298446375493039647851519295488 * C ^ 103 * D ^ 14 +
      440041617091069337130578704874904404106543104 * C ^ 104 * D ^ 13 +
      64642176635956007137230522723569795217817600 * C ^ 105 * D ^ 12 +
      6746217319264979488466608807042512498458624 * C ^ 106 * D ^ 11 +
      475107054449374603171796938140884317241344 * C ^ 107 * D ^ 10 +
      18167421973743486594156543958148824170496 * C ^ 108 * D ^ 9 +
      206128188247028910818782239251234816 * C ^ 109 * D ^ 8 +
      8280576727775488740913975612407808 * C ^ 110 * D ^ 7 +
      6964804967415556613825722426637418496 * C ^ 111 * D ^ 6 +
      845819049607844864898757056171868160 * C ^ 112 * D ^ 5 +
      43856607226279589044811615011078144 * C ^ 113 * D ^ 4 +
      909330591865566361459062267183104 * C ^ 114 * D ^ 3 +
      400729892858819415346511872 * C ^ 115 * D ^ 2 +
      2786498158670742017802240 * C ^ 116 * D + 11582709938119507968000 * C ^ 117 := by
    unfold P_F3 Q_F; ring
  rw [hid]; positivity

theorem phiF3_11_le : phiF3 1 1 ≤ 440592962540047 / 50331648000000 := by
  unfold phiF3 P_F3 Q_F; norm_num

theorem phiF3_21_le : phiF3 2 1 ≤ 17507692197417606407 / 5230176601500000000 := by
  unfold phiF3 P_F3 Q_F; norm_num

theorem inv_sqrt_two_le : 1 / Real.sqrt 2 ≤ (99 / 140 : ℝ) := by
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
  have hsq : (1 * 140 : ℝ) ^ 2 ≤ (99 * Real.sqrt 2) ^ 2 := by
    rw [one_mul, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact le_of_sq_le_sq hsq (by positivity)

theorem sqrt_div_le_amgm {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Real.sqrt (a / b) ≤ (2500 * a * b ^ 3 + t ^ 2) / (100 * b ^ 2 * t) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : Real.sqrt (a / b) * (100 * b ^ 2 * t) = 2 * (50 * b * Real.sqrt (a * b)) * t := by
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    field_simp [hsb]; rw [Real.sq_sqrt hb.le]; ring
  rw [h1]
  have hsq : 0 ≤ (50 * b * Real.sqrt (a * b) - t) ^ 2 := sq_nonneg _
  have hr : (50 * b * Real.sqrt (a * b)) ^ 2 = 2500 * a * b ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  nlinarith

def P_F4 (C D : ℝ) : ℝ :=
  10000020 * D ^ 48 + 1223591101 * C * D ^ 47 + 23505948562 * C ^ 2 * D ^ 46 + 786164744899 * C ^ 3 * D ^ 45 +
  4337059626195 * C ^ 4 * D ^ 44 + 112780527507555 * C ^ 5 * D ^ 43 + 484283345248635 * C ^ 6 * D ^ 42 + 3344851522602918 * C ^ 7 * D ^ 41 +
  38649774446962168 * C ^ 8 * D ^ 40 + 37645766891383192 * C ^ 9 * D ^ 39 + 542958778383558208 * C ^ 10 * D ^ 38 + 2796112402604715008 * C ^ 11 * D ^ 37 +
  1763951528256000512 * C ^ 12 * D ^ 36 + 16189508143727820800 * C ^ 13 * D ^ 35 + 85298532280323244032 * C ^ 14 * D ^ 34 + 30122864559448625152 * C ^ 15 * D ^ 33 +
  109003425112792547328 * C ^ 16 * D ^ 32 + 1083527116071935541248 * C ^ 17 * D ^ 31 + 213074398307784294400 * C ^ 18 * D ^ 30 + 340935408740653662208 * C ^ 19 * D ^ 29 +
  4191122257938346934272 * C ^ 20 * D ^ 28 + 2492752471115202822144 * C ^ 21 * D ^ 27 + 829340357915958312960 * C ^ 22 * D ^ 26 + 3957738640277779251200 * C ^ 23 * D ^ 25 +
  8736464955530536812544 * C ^ 24 * D ^ 24 + 940808566087128842240 * C ^ 25 * D ^ 23 + 829340357915958312960 * C ^ 26 * D ^ 22 + 6875774358747301806080 * C ^ 27 * D ^ 21 +
  1735080973400483561472 * C ^ 28 * D ^ 20 + 340935408740653662208 * C ^ 29 * D ^ 19 + 1128705709131658035200 * C ^ 30 * D ^ 18 + 1128739740753216012288 * C ^ 31 * D ^ 17 +
  63487716955169947648 * C ^ 32 * D ^ 16 + 32773721202021400576 * C ^ 33 * D ^ 15 + 164005601779825311744 * C ^ 34 * D ^ 14 + 5042141989623810048 * C ^ 35 * D ^ 13 +
  1763951528256000512 * C ^ 36 * D ^ 12 + 6119360669662539776 * C ^ 37 * D ^ 11 + 441211546790368960 * C ^ 38 * D ^ 10 + 37645766891383192 * C ^ 39 * D ^ 9 +
  80900759837460544 * C ^ 40 * D ^ 8 + 3775295125952847 * C ^ 41 * D ^ 7 + 670023812589514 * C ^ 42 * D ^ 6 + 252323760722657 * C ^ 43 * D ^ 5 +
  3160206320400 * C ^ 44 * D ^ 4 + 1697356876546 * C ^ 45 * D ^ 3 + 43121179769 * C ^ 46 * D ^ 2 + 2491012967 * C ^ 47 * D +
  27524549 * C ^ 48

def phiF4 (C D : ℝ) : ℝ :=
  P_F4 C D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 45 * Q_F C D)

def rhoF4 : ℝ := 4178 / 10000
def rhoEO4 : ℝ := 4178 / 10000

theorem phiF4_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF4 C D := by
  unfold phiF4 P_F4 Q_F; positivity

theorem phiF4_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (C + D) / (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) ≤ phiF4 C D := by
  unfold phiF4
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hs : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 45 * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hid : P_F4 C D * (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) -
      (C + D) * (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 45 * Q_F C D) =
      (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) * (
      20 * D ^ 48 + 663591101 * C * D ^ 47 +
      8545948562 * C ^ 2 * D ^ 46 + 530404744899 * C ^ 3 * D ^ 45 +
      1176859626195 * C ^ 4 * D ^ 44 + 82602687507555 * C ^ 5 * D ^ 43 +
      251907905248635 * C ^ 6 * D ^ 42 + 1859215282602918 * C ^ 7 * D ^ 41 +
      30594310106962168 * C ^ 8 * D ^ 40 + 75291383192 * C ^ 9 * D ^ 39 +
      389414313023558208 * C ^ 10 * D ^ 38 + 2244052365244715008 * C ^ 11 * D ^ 37 +
      3527896000512 * C ^ 12 * D ^ 36 + 11147376238367820800 * C ^ 13 * D ^ 35 +
      72334027584723244032 * C ^ 14 * D ^ 34 + 60245608625152 * C ^ 15 * D ^ 33 +
      45515835132802547328 * C ^ 16 * D ^ 32 + 961763393342495541248 * C ^ 17 * D ^ 31 +
      426147944294400 * C ^ 18 * D ^ 30 + 681869453662208 * C ^ 19 * D ^ 29 +
      3691425729682586934272 * C ^ 20 * D ^ 28 + 1820951437878242822144 * C ^ 21 * D ^ 27 +
      1658677398312960 * C ^ 22 * D ^ 26 + 3016931955804019251200 * C ^ 23 * D ^ 25 +
      7755314460491536812544 * C ^ 24 * D ^ 24 + 1881613368842240 * C ^ 25 * D ^ 23 +
      1658677398312960 * C ^ 26 * D ^ 22 + 6203973325510341806080 * C ^ 27 * D ^ 21 +
      1235384445144723561472 * C ^ 28 * D ^ 20 + 681869453662208 * C ^ 29 * D ^ 19 +
      915631736971818035200 * C ^ 30 * D ^ 18 + 1006976018023776012288 * C ^ 31 * D ^ 17 +
      126975179947648 * C ^ 32 * D ^ 16 + 2650916888181400576 * C ^ 33 * D ^ 15 +
      151041097084225311744 * C ^ 34 * D ^ 14 + 10084263810048 * C ^ 35 * D ^ 13 +
      3527896000512 * C ^ 36 * D ^ 12 + 5567300632302539776 * C ^ 37 * D ^ 11 +
      287667081430368960 * C ^ 38 * D ^ 10 + 75291383192 * C ^ 39 * D ^ 9 +
      72845295497460544 * C ^ 40 * D ^ 8 + 2289658885952847 * C ^ 41 * D ^ 7 +
      437648372589514 * C ^ 42 * D ^ 6 + 222145920722657 * C ^ 43 * D ^ 5 +
      6320400 * C ^ 44 * D ^ 4 + 1441596876546 * C ^ 45 * D ^ 3 +
      28161179769 * C ^ 46 * D ^ 2 + 1931012967 * C ^ 47 * D +
      17524549 * C ^ 48) := by
    unfold P_F4 Q_F; ring
  have hnn : 0 ≤ P_F4 C D * (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) -
      (C + D) * (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 45 * Q_F C D) := by
    rw [hid]; positivity
  linarith

set_option maxRecDepth 20000 in
theorem phiF4_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF4 (2 * C) D + phiF4 (2 * C) (C + D) + phiF4 (2 * D) (C + D) ≤ rhoF4 * phiF4 C D := by
  unfold phiF4 rhoF4
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have hP0 : 0 < P_F4 (2 * C) D := by unfold P_F4; positivity
  have hP1 : 0 < P_F4 (2 * C) (C + D) := by unfold P_F4; positivity
  have hP2 : 0 < P_F4 (2 * D) (C + D) := by unfold P_F4; positivity
  set T2 : ℝ := 50 * D ^ 2 + 80 * C * D + 11 * C ^ 2
  set T3 : ℝ := 50 * C ^ 2 + 80 * C * D + 11 * D ^ 2
  have hT2 : 0 < T2 := by dsimp [T2]; positivity
  have hT3 : 0 < T3 := by dsimp [T3]; positivity
  have hsCD : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  -- Eliminate all square roots via `1/√2 ≤ 99/140` and `sqrt_div_le_amgm`!
  have hE_le : P_F4 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * Real.sqrt (2 * C * D) * (2 * C + D) ^ 45 * Q_F (2 * C) D) ≤
      (99 / 560 : ℝ) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (2 * C + D) ^ 45 * Q_F (2 * C) D)) := by
    have hsr : Real.sqrt (2 * C * D) = Real.sqrt 2 * Real.sqrt (C * D) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    rw [hsr]
    have hlhs : P_F4 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * (Real.sqrt 2 * Real.sqrt (C * D)) * (2 * C + D) ^ 45 * Q_F (2 * C) D) =
        (1 / Real.sqrt 2 / 4) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (2 * C + D) ^ 45 * Q_F (2 * C) D)) := by
      field_simp [hs2.ne', hsCD.ne', hC.ne', hD.ne', hQE.ne']; ring
    rw [hlhs]
    have h1 : 1 / Real.sqrt 2 / 4 ≤ 99 / 560 := by linarith [inv_sqrt_two_le]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hO0_le : P_F4 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * Real.sqrt (2 * C * (C + D)) * (3 * C + D) ^ 45 * Q_F (2 * C) (C + D)) ≤
      (99 / 56000 : ℝ) * (D ^ 2 * (2500 * D * (C + D) ^ 3 + T2 ^ 2) * P_F4 (2 * C) (C + D) /
        (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 4 * T2 * (3 * C + D) ^ 45 * Q_F (2 * C) (C + D))) := by
    have hsr : Real.sqrt (2 * C * (C + D)) = Real.sqrt 2 * Real.sqrt (C * D) / Real.sqrt (D / (C + D)) := by
      rw [Real.sqrt_div hD.le, Real.sqrt_mul hC.le, mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul hC.le]
      have hsC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
      have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
      have hsS : Real.sqrt (C + D) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsC, hsD, hsS]
    rw [hsr]
    have h1 : (1 / Real.sqrt 2 / 4) * Real.sqrt (D / (C + D)) ≤ (99 / 560 : ℝ) * ((2500 * D * (C + D) ^ 3 + T2 ^ 2) / (100 * (C + D) ^ 2 * T2)) := by
      exact mul_le_mul (by linarith [inv_sqrt_two_le]) (sqrt_div_le_amgm hD (by positivity) hT2) (Real.sqrt_nonneg _) (by norm_num)
    have hlhs : P_F4 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * (Real.sqrt 2 * Real.sqrt (C * D) / Real.sqrt (D / (C + D))) * (3 * C + D) ^ 45 * Q_F (2 * C) (C + D)) =
        ((1 / Real.sqrt 2 / 4) * Real.sqrt (D / (C + D))) *
          (D ^ 2 * P_F4 (2 * C) (C + D) / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 2 * (3 * C + D) ^ 45 * Q_F (2 * C) (C + D))) := by
      have hsR : Real.sqrt (D / (C + D)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs2.ne', hsCD.ne', hsR, hC.ne', hD.ne', hQO0.ne']; ring
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    field_simp [hC.ne', hD.ne', hsCD.ne', hT2.ne', hQO0.ne']; ring
  have hO1_le : P_F4 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * Real.sqrt (2 * D * (C + D)) * (C + 3 * D) ^ 45 * Q_F (2 * D) (C + D)) ≤
      (99 / 56000 : ℝ) * (C ^ 2 * (2500 * C * (C + D) ^ 3 + T3 ^ 2) * P_F4 (2 * D) (C + D) /
        (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 4 * T3 * (C + 3 * D) ^ 45 * Q_F (2 * D) (C + D))) := by
    have hsr : Real.sqrt (2 * D * (C + D)) = Real.sqrt 2 * Real.sqrt (C * D) / Real.sqrt (C / (C + D)) := by
      rw [Real.sqrt_div hC.le, Real.sqrt_mul hC.le, mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul hD.le]
      have hsC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
      have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
      have hsS : Real.sqrt (C + D) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsC, hsD, hsS]
    rw [hsr]
    have h1 : (1 / Real.sqrt 2 / 4) * Real.sqrt (C / (C + D)) ≤ (99 / 560 : ℝ) * ((2500 * C * (C + D) ^ 3 + T3 ^ 2) / (100 * (C + D) ^ 2 * T3)) := by
      exact mul_le_mul (by linarith [inv_sqrt_two_le]) (sqrt_div_le_amgm hC (by positivity) hT3) (Real.sqrt_nonneg _) (by norm_num)
    have hlhs : P_F4 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * (Real.sqrt 2 * Real.sqrt (C * D) / Real.sqrt (C / (C + D))) * (C + 3 * D) ^ 45 * Q_F (2 * D) (C + D)) =
        ((1 / Real.sqrt 2 / 4) * Real.sqrt (C / (C + D))) *
          (C ^ 2 * P_F4 (2 * D) (C + D) / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 2 * (C + 3 * D) ^ 45 * Q_F (2 * D) (C + D))) := by
      have hsR : Real.sqrt (C / (C + D)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs2.ne', hsCD.ne', hsR, hC.ne', hD.ne', hQO1.ne']; ring
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    field_simp [hC.ne', hD.ne', hsCD.ne', hT3.ne', hQO1.ne']; ring
  refine (add_le_add (add_le_add hE_le hO0_le) hO1_le).trans ?_
  set M := 10000 * 56000 * 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 61 *
      (2 * C + D) ^ 45 * (3 * C + D) ^ 45 * (C + 3 * D) ^ 45 *
      Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * T2 * T3
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((4178 / 10000 : ℝ) * (P_F4 C D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 45 * Q_F C D)) -
      ((99 / 560 : ℝ) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (2 * C + D) ^ 45 * Q_F (2 * C) D)) +
       (99 / 56000 : ℝ) * (D ^ 2 * (2500 * D * (C + D) ^ 3 + T2 ^ 2) * P_F4 (2 * C) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 4 * T2 * (3 * C + D) ^ 45 * Q_F (2 * C) (C + D))) +
       (99 / 56000 : ℝ) * (C ^ 2 * (2500 * C * (C + D) ^ 3 + T3 ^ 2) * P_F4 (2 * D) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 4 * T3 * (C + 3 * D) ^ 45 * Q_F (2 * D) (C + D))))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((4178 / 10000 : ℝ) * (P_F4 C D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 45 * Q_F C D)) -
      ((99 / 560 : ℝ) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (2 * C + D) ^ 45 * Q_F (2 * C) D)) +
       (99 / 56000 : ℝ) * (D ^ 2 * (2500 * D * (C + D) ^ 3 + T2 ^ 2) * P_F4 (2 * C) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 4 * T2 * (3 * C + D) ^ 45 * Q_F (2 * C) (C + D))) +
       (99 / 56000 : ℝ) * (C ^ 2 * (2500 * C * (C + D) ^ 3 + T3 ^ 2) * P_F4 (2 * D) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 4 * T3 * (C + 3 * D) ^ 45 * Q_F (2 * D) (C + D))))) =
      (C + D) ^ 16 * (
        4178 * 56000 * (2 * C + D) ^ 45 * (3 * C + D) ^ 45 * (C + 3 * D) ^ 45 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * T2 * T3 * P_F4 C D
        - 10000 * 99 * (
            100 * (C + D) ^ 45 * (3 * C + D) ^ 45 * (C + 3 * D) ^ 45 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * T2 * T3 * P_F4 (2 * C) D
            + (2500 * D * (C + D) ^ 3 + T2 ^ 2) * D ^ 2 * (C + D) ^ 41 * (2 * C + D) ^ 45 * (C + 3 * D) ^ 45 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * T3 * P_F4 (2 * C) (C + D)
            + (2500 * C * (C + D) ^ 3 + T3 ^ 2) * C ^ 2 * (C + D) ^ 41 * (2 * C + D) ^ 45 * (3 * C + D) ^ 45 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * T2 * P_F4 (2 * D) (C + D))) := by
    dsimp only [M]
    generalize Q_F C D = q0 at hQ0 ⊢
    generalize Q_F (2 * C) D = qe at hQE ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 ⊢
    generalize Q_F (2 * D) (C + D) = qo1 at hQO1 ⊢
    generalize Real.sqrt (C * D) = sCD at hsCD ⊢
    field_simp
    ring
  rw [hclear]
  have hid : (C + D) ^ 16 * (
        4178 * 56000 * (2 * C + D) ^ 45 * (3 * C + D) ^ 45 * (C + 3 * D) ^ 45 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * T2 * T3 * P_F4 C D
        - 10000 * 99 * (
            100 * (C + D) ^ 45 * (3 * C + D) ^ 45 * (C + 3 * D) ^ 45 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * T2 * T3 * P_F4 (2 * C) D
            + (2500 * D * (C + D) ^ 3 + T2 ^ 2) * D ^ 2 * (C + D) ^ 41 * (2 * C + D) ^ 45 * (C + 3 * D) ^ 45 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * T3 * P_F4 (2 * C) (C + D)
            + (2500 * C * (C + D) ^ 3 + T3 ^ 2) * C ^ 2 * (C + D) ^ 41 * (2 * C + D) ^ 45 * (3 * C + D) ^ 45 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * T2 * P_F4 (2 * D) (C + D))) =
      14610878143215646175615100817641600000000 * D ^ 209 +
      926868815571892533564863350209111048000000 * C * D ^ 208 +
      10078340265931961086898906721115557232200000 * C ^ 2 * D ^ 207 +
      234557708880599504911104973974936984600000 * C ^ 3 * D ^ 206 +
      38187228975667150818541398075793287766223388000 * C ^ 4 * D ^ 205 +
      1582206870311664964936618946550351462862135344000 * C ^ 5 * D ^ 204 +
      66064765703776184654750424120816538126813068000 * C ^ 6 * D ^ 203 +
      2817539741675547231794564234182454968195414752000 * C ^ 7 * D ^ 202 +
      124501223962803105119087357967742868446625743505472000 * C ^ 8 * D ^ 201 +
      8621974227856717915643253409244279453213031795014304000 * C ^ 9 * D ^ 200 +
      307292938611565853564362255554518585537124409708260000000 * C ^ 10 * D ^ 199 +
      6938462558705109794865887584420714549818034349781249384000 * C ^ 11 * D ^ 198 +
      100685401612459728339862609576173028237611520790105435172000 * C ^ 12 * D ^ 197 +
      787272184560204419831964132394409530001429907814223880672000 * C ^ 13 * D ^ 196 +
      57368111075586000075192746473476714120583948435662529860000 * C ^ 14 * D ^ 195 +
      1243650201599340637411487705480189141545332948306335980848000 * C ^ 15 * D ^ 194 +
      3406722513437815870333311042891388815908041232067091746838872000 * C ^ 16 * D ^ 193 +
      116999663086730521156464653603771269112003836040891444819556096000 * C ^ 17 * D ^ 192 +
      2215705510640706880440207384534100371688722314028181446969933384000 * C ^ 18 * D ^ 191 +
      27709951069867552611686999963751357340916926205280832392633547608000 * C ^ 19 * D ^ 190 +
      223698119537081334684846012806799842895053423242605039222622712196000 * C ^ 20 * D ^ 189 +
      879339870969475048326072104307981411016018775308880797715030872608000 * C ^ 21 * D ^ 188 +
      303732732026692451749837192893525904262345120722466370297274099764000 * C ^ 22 * D ^ 187 +
      128954604464358257421491363794942701900419406027256785465212869815600000 * C ^ 23 * D ^ 186 +
      5207492661469709102080278924882064351200373027227535053524897332210704000 * C ^ 24 * D ^ 185 +
      105640055518719237604970613613281655393196745049892702130892726123904496000 * C ^ 25 * D ^ 184 +
      1495419398934387690682303304882862770577440848148651083174534024194492048000 * C ^ 26 * D ^ 183 +
      16294804430189820924335441700691543126317795307884587977859096170991640168000 * C ^ 27 * D ^ 182 +
      140974749787007674915576411635841917091263728462285372855985334200831867708000 * C ^ 28 * D ^ 181 +
      960883285573146691339978984084040590969204329460859025094870411051118615088000 * C ^ 29 * D ^ 180 +
      4869131629947525247979603942523534058620497994979127763527889131194823225244000 * C ^ 30 * D ^ 179 +
      14996832894955626376197333997176856416215343182432303888617717588531417654656000 * C ^ 31 * D ^ 178 +
      3273265471282243592162723265851607826988528577519345666369644358230815357272000 * C ^ 32 * D ^ 177 +
      26147606663621555037246916769706888845895609500308810217160515176172078637264000 * C ^ 33 * D ^ 176 +
      6393083016797092954899937682392079622006529194981534913023101855429961438641952000 * C ^ 34 * D ^ 175 +
      118217417673667598322664667246529949942428236650934186687996489319683414521361424000 * C ^ 35 * D ^ 174 +
      1354477380617546702455891958224062931718457454804274342679122060839311200791494384000 * C ^ 36 * D ^ 173 +
      11868957354471469308623847741199828926998387587964272944517671629027326793000719872000 * C ^ 37 * D ^ 172 +
      85488673138900873857732787118857817811915580555214339829913607013447567023257125024000 * C ^ 38 * D ^ 171 +
      521881881616743672610180178920583506332413463211215733995622882381699599367868960592000 * C ^ 39 * D ^ 170 +
      2731960941015149702716265325201211059292567289852795767739906630752844535081846772320000 * C ^ 40 * D ^ 169 +
      12252326456851694376953742546133620613062186375308947139237319249466683658419556156464000 * C ^ 41 * D ^ 168 +
      46443988669380606609282537197735912149223489703866599278924140760685502050352504633760000 * C ^ 42 * D ^ 167 +
      144102265794639890152963931884159548185737484905828303358555050769310724449251338402272000 * C ^ 43 * D ^ 166 +
      341734908388052024596523755112522665211953987879037235505442988635698944790753418594160000 * C ^ 44 * D ^ 165 +
      531919411693677752509717492003588835204531507829501191363505214083709184242594424566800000 * C ^ 45 * D ^ 164 +
      507789659538143600231294021292050015030635723212931876460804107944865163081302898269360000 * C ^ 46 * D ^ 163 +
      3777096414617547959608637307503472953558834035279472831522458884963355152756088457481776000 * C ^ 47 * D ^ 162 +
      41162951104199933720733350718912726762867724682637172053768955883247094999498800841563504000 * C ^ 48 * D ^ 161 +
      248382354282244711331087922841008319139276390189891930365588428570799835013563529339058080000 * C ^ 49 * D ^ 160 +
      962211137713490944751539370811106083226819547259311411968539003000477553528348615064198304000 * C ^ 50 * D ^ 159 +
      2415095843598971778277248184250827123713346145302180936083760236534039965971986036806344368000 * C ^ 51 * D ^ 158 +
      4705812210748265909449998336911482112768601603906306588943235206492162383250058895567488112000 * C ^ 52 * D ^ 157 +
      33607533300911381168779821223196359143856769063737958793730293398049683077383616396193410912000 * C ^ 53 * D ^ 156 +
      405138651778177527014478512392050477859552619263953010215134917593025587530885041652358789824000 * C ^ 54 * D ^ 155 +
      3408534720468688552231296568717440995765294456542270362966613273247952316838908755059227708688000 * C ^ 55 * D ^ 154 +
      21418247642502906849192174412323680378634549971455437360252621770289462064055130042350267429280000 * C ^ 56 * D ^ 153 +
      108270735747079843197213192568845925364575260076028270427178692096535106228273361021943468351312000 * C ^ 57 * D ^ 152 +
      457304643615109638932376821222996553331644116315667902318138441898657847371973373549868233535168000 * C ^ 58 * D ^ 151 +
      1638722780206359344149778999083619028689095467665014011667828525450303518641906149919955391758720000 * C ^ 59 * D ^ 150 +
      4973389668687963855853214650919642849824136836561954934493613455352303478526894010995382772373616000 * C ^ 60 * D ^ 149 +
      12513486982223009483425224501765135599658625520980686736908019063530222849124002723118921388228464000 * C ^ 61 * D ^ 148 +
      24670920008887379049767920851926287612791135990692904476222873624171619032267641319511235902912080000 * C ^ 62 * D ^ 147 +
      32884829079653309552980462192581131159112495813497221948436961045778297704615161089101312182576624000 * C ^ 63 * D ^ 146 +
      18839631289428789573139519136245897488487772816906503835809171782825588938403347886298261524177072000 * C ^ 64 * D ^ 145 +
      57357021247966470888979269977973582790928878522381429577873278415563376775911655269969726988275904000 * C ^ 65 * D ^ 144 +
      939215462167749859272550687898484393981584098547628332218308297350920052606628185920747917412045328000 * C ^ 66 * D ^ 143 +
      6612791712365870228353770330941279852497882139721759476611063799568006362299908183804366965076832896000 * C ^ 67 * D ^ 142 +
      31551497920674009306040943588228534606334201286377167448269765634583146845647709568813992449055814920000 * C ^ 68 * D ^ 141 +
      118388639791422227768322459387431150155401998454430599011149480528374308154663077245875665379215318048000 * C ^ 69 * D ^ 140 +
      369926181046628335182102227931597268068955024574984264848952062890682698212026965705559006894396921240000 * C ^ 70 * D ^ 139 +
      983485561928331514341404230237429852276766895107892077809439350706343363209317611786598474735920008784000 * C ^ 71 * D ^ 138 +
      2225247795387477284202620233706835519140651979268626362495180607364665236870410612400947858671769145312000 * C ^ 72 * D ^ 137 +
      4194292627851406177109612671776256274013395155574524356169107574791668889494275441022995851512975324400000 * C ^ 73 * D ^ 136 +
      6205809111636563395251732340498359307253276095964982890789286392355558425474408687189586614633958722976000 * C ^ 74 * D ^ 135 +
      6108009551252849005274973091844717160898980787553008077824595778212793745982402400548632690248184177072000 * C ^ 75 * D ^ 134 +
      1965854330557379534481377512795055392855200902620400154486683621122148033307344181516029552668997605336000 * C ^ 76 * D ^ 133 +
      4364151769031168174578093842737370590426082413792672929159238634688366913519432394704497874161657414992000 * C ^ 77 * D ^ 132 +
      79468359396273640222928611863486221815452370661285134549567035145918766410356573587366954212859842185112000 * C ^ 78 * D ^ 131 +
      460641854626007912706574524548593656766268511057521397786686078800174140663403959355403213498899381779920000 * C ^ 79 * D ^ 130 +
      1780305801151794089756140674761031990918970701441611755562563231067401603238984334904343585488704946302368000 * C ^ 80 * D ^ 129 +
      5456013906056530708394811646254040705245417751784608229011675179800766552713529866050721093120391159306976000 * C ^ 81 * D ^ 128 +
      14165793852771090249794318299480161030443247002867358394730115166915148583607517373306231750398182436425648000 * C ^ 82 * D ^ 127 +
      32116124295256270451404140227672557261965459257517835101168475111582849322432282409829985008672319152195104000 * C ^ 83 * D ^ 126 +
      64453653132420825562361056298747504244249877240995481913870129716215880848696526294536606779277102401830680000 * C ^ 84 * D ^ 125 +
      114891238007061887222103180249894234879003310405836026381303692617785356250290701654427749126955136972758368000 * C ^ 85 * D ^ 124 +
      180896134660979933944624623444140252921936555022379558595621204426321887704701410658733416418402158557659592000 * C ^ 86 * D ^ 123 +
      247366494345504790879586146570776669240381645162888783965282594735288537099159132860338076009316301548142384000 * C ^ 87 * D ^ 122 +
      283202757108031987429666858766997002518570483082853502512949475423185836662710420054548792245185462772209984000 * C ^ 88 * D ^ 121 +
      250137027835620368165161396522637473689416795828368145246229651697319671116019833892819426726863390309980336000 * C ^ 89 * D ^ 120 +
      137049517716795730523488784762617564427323719018354897324258132718678237887262437830614236912279184202210208000 * C ^ 90 * D ^ 119 +
      30610284457440000801172274706928291938512666261968168737750987731069309985579606360724805295513280086509008000 * C ^ 91 * D ^ 118 +
      218231590982903023896153217379787396879152153507395722762118244112025357841835967417162103203197759228657096000 * C ^ 92 * D ^ 117 +
      1289301399715372661817886774230609682417544787727659501199155861924645263466745110693747704969740692849698384000 * C ^ 93 * D ^ 116 +
      4162860479895351615825465831371063184313482488796248107033487525783103208182763734664598651296953158134547240000 * C ^ 94 * D ^ 115 +
      9946211423821159652436085590209162575255494257097318980242158203551837866341468202611887381097771103845052080000 * C ^ 95 * D ^ 114 +
      19551900007513957847012881749419789883215102852037107905602651643171637620358128238941201576701259153755360224000 * C ^ 96 * D ^ 113 +
      33095990478864573475508681512542499628148936263982221235973874795489270247058708494239321362185564174858195488000 * C ^ 97 * D ^ 112 +
      49260830904029395533598517647248295809686029203190133335136461760715068011238760330777982261972135769936323456000 * C ^ 98 * D ^ 111 +
      64967458563536971572110850024486743479280649205580945437243080692513704387418440756083979105586754226292505712000 * C ^ 99 * D ^ 110 +
      75754425517757808965257527512610916540788293287043532797241328632516529351565889939769844306191730899641403952000 * C ^ 100 * D ^ 109 +
      77090663052492477614743232070904531300511711467203887923110940841717919660193088630861356400208947751053810176000 * C ^ 101 * D ^ 108 +
      66434606679497053052145861322945405642689942948551958435951836127442579793420492893264789405143888985397150912000 * C ^ 102 * D ^ 107 +
      45320350275007658126614156679508744221559711574413067377795888260022974280110750904790944314076983708597020400000 * C ^ 103 * D ^ 106 +
      20384085264351946894560511222456604785873126321696904172900864208798638005762837545445793369612273508064694304000 * C ^ 104 * D ^ 105 +
      2350583883987314826756550691702788945573627768904205641282667890319874402945178690861101547843577667803737616000 * C ^ 105 * D ^ 104 +
      2720204107015001284326721434978553887670078425494664934256919129445680592101399878276959724706659881928717664000 * C ^ 106 * D ^ 103 +
      29034650419741749163826876694818980013616580586911638059188714241287281400481976246265442278556807348697269088000 * C ^ 107 * D ^ 102 +
      80621726016671483147801034605354024104401214219322846658289700460559806336447054519655496084316069296015498352000 * C ^ 108 * D ^ 101 +
      146990887459002790284054294764099254157613210000837867876012075934540958616575074669869633176913255203298154160000 * C ^ 109 * D ^ 100 +
      210213956918738965243982301821580506979404099979183503412984986466854779374529604793665641384072621003900598448000 * C ^ 110 * D ^ 99 +
      250897135135789209698925530390716026910082418366066922652504956272464860343190986199977655559892459327094774800000 * C ^ 111 * D ^ 98 +
      255522665974050766942835960740298310985618936744492712227026382404441141823978693694363100002324707567180269584000 * C ^ 112 * D ^ 97 +
      221999835303300085495916687780587645403031873522194429830317525374169482204270369126283588734780920416588530016000 * C ^ 113 * D ^ 96 +
      160834469846577651121097288790222982337294070246956531130908778731068735205807590831604055067776343378833887648000 * C ^ 114 * D ^ 95 +
      91237461172337429371491884547756188031500528058067527141075425677605757081099578373966430893095463097695319376000 * C ^ 115 * D ^ 94 +
      33819589760837565003372649343077028686634023364140910987431824646891407098300808317957406950942135715364175728000 * C ^ 116 * D ^ 93 +
      3066466430007939830462673155211366863613912343098433713779990571927143120240057070357219890214388677631888544000 * C ^ 117 * D ^ 92 +
      2765021170958012804910206884214204587829016355970355406262169262926141871133371565784530208027217286334854496000 * C ^ 118 * D ^ 91 +
      26025124436438788481355590995374044529497136985191529569565431435815107815570214340391450544274050011055640240000 * C ^ 119 * D ^ 90 +
      59362082005275500548948203386484181526378377117298883570792654946764154935236154895944335809272072489553577056000 * C ^ 120 * D ^ 89 +
      88609045394027037573694841246646466916640736862854676559535988534725860309181097019599170483990300128270695920000 * C ^ 121 * D ^ 88 +
      103981412404419029973709965778438153827829606808498842486278378716734076614272710940820917931030050884840137792000 * C ^ 122 * D ^ 87 +
      102452080009297430828990030394297143540961057384320474200401495660572639526444251462220281605694580815280133696000 * C ^ 123 * D ^ 86 +
      87100073446850699739757221711142633388391882993898337051508637580674640847124609685491521055756585632377728816000 * C ^ 124 * D ^ 85 +
      64428223391605899379925858009022017674931424795134613758043751121634928593645774852650396072996082470036464464000 * C ^ 125 * D ^ 84 +
      41226344923884544949801280881723869037033646296716271772555449495427862526655022886172121400789810726190365520000 * C ^ 126 * D ^ 83 +
      22302415886557859865817932692494571955435023115511645292844012013151059944600326096074053903494375784424493520000 * C ^ 127 * D ^ 82 +
      9655900925510235767555444910468869640850466306874273455857872650128656206132190904555540569453186495608097232000 * C ^ 128 * D ^ 81 +
      2906479558281170270259365306520866094287244308563966572337418985105557056218557955079816343018011692756510208000 * C ^ 129 * D ^ 80 +
      361583935921698702918930183172671376928969002197181709261361364548906816382470208928744657140906132593374440000 * C ^ 130 * D ^ 79 +
      85652615443170724124102866310624339882874989549160865175932098686924723215493073520316554452721137826440168000 * C ^ 131 * D ^ 78 +
      584600010614535733187623290046624702811007596514696069957372526011847009096628814287608228143182915126785340000 * C ^ 132 * D ^ 77 +
      1028312916865614452931248026804117891802726574596552955435743173685168970360234949242165735077327801307615920000 * C ^ 133 * D ^ 76 +
      1144815532922532262059675112804589374264618334786768974134179604845748131680478224417276779058422946997800828000 * C ^ 134 * D ^ 75 +
      983337977338940741330449354331437859919358665404010318095835900091042186248772931357062237597729324962588816000 * C ^ 135 * D ^ 74 +
      698093030965002747412345023614145752115690758588814003970726460741626779160911267952569879721798784186887520000 * C ^ 136 * D ^ 73 +
      419967302230123656987075512236594931117493018802323403688132816578814424698480161927251040479104639142393392000 * C ^ 137 * D ^ 72 +
      214288002535315935531765353233500274546732721491511934895608671812215304685189482532684786584429130765141184000 * C ^ 138 * D ^ 71 +
      90646225561800628779982425410700951431931097131780315112392880633588547392993660991601505020641106870935464000 * C ^ 139 * D ^ 70 +
      29771382193550250621118552350204160194943820246527373080914195228466625171179050014310640173861883075457060000 * C ^ 140 * D ^ 69 +
      6225860725563423142245124173994023058899290443399710793924087719809187397494146262307188119378523045615120000 * C ^ 141 * D ^ 68 +
      169095624505941997260695433593364261286321918337849070339387481310695771978727675250255404018887143035332000 * C ^ 142 * D ^ 67 +
      82264843265161688305204587923029963919298585674973744227683924488240517963073124090751689315277303553728000 * C ^ 143 * D ^ 66 +
      921103242014667470101918467123158076165865679710278287225183355359359109971973375150275650685727510214536000 * C ^ 144 * D ^ 65 +
      1252010525933868136407347745308552333600848523255235666999771344691069532182080062180361364042953057700128000 * C ^ 145 * D ^ 64 +
      1085254388340846105440954373485486469912254557643813549685293610847197791560955750922092960214775899273160000 * C ^ 146 * D ^ 63 +
      735265887956950533775739736786913917315441454082160265634537369382804496321952423363578297443346173768328000 * C ^ 147 * D ^ 62 +
      417782858754557340070996657142164211872771040656816225609476699744553007662880785913328297226894434712452000 * C ^ 148 * D ^ 61 +
      205179357989330970899688603484677145425982903211061265790930277055478790758933643905192662524207350509696000 * C ^ 149 * D ^ 60 +
      88124324239128046606361459296508466654277032844974342434985748874790683349612628340736628169971542887908000 * C ^ 150 * D ^ 59 +
      33091143612091869707775181253972725733030827075679554018600485033763919177442801170637645172542838610912000 * C ^ 151 * D ^ 58 +
      10730151992150715222766737395960904007930132387441708937029148652257177570820852855066828059726641278128000 * C ^ 152 * D ^ 57 +
      2912802428832499918728228847850621650321154986308231054988786109733066532836719462461367008817059050528000 * C ^ 153 * D ^ 56 +
      615691923056473327405973446659831901300187958667320022963030776782034766319222119536885674711333134032000 * C ^ 154 * D ^ 55 +
      81878923211766043439932267217681250144222975295121749148279501028844143999248864463790874986225932296000 * C ^ 155 * D ^ 54 +
      610193531896696878793023393840189912227246090579298865289214665885954579604509325431707697434109788000 * C ^ 156 * D ^ 53 +
      205502713402225303808844360488594124035428333878440170487215455789940364487209223810588464257750208000 * C ^ 157 * D ^ 52 +
      3318089071351243790566710850555807761279995929617863406917213403772791107465327128499098849800308636000 * C ^ 158 * D ^ 51 +
      2935243941375527483668481326616934209917829234523219376940024336645173683213192784040937927624593424000 * C ^ 159 * D ^ 50 +
      1622058620477975446805722796578453440706594432677775404603352367128865538905247048691216418976020552000 * C ^ 160 * D ^ 49 +
      690614476731618064300644592695374742892976036677698841594496300988238402281220976704577582018954000000 * C ^ 161 * D ^ 48 +
      242338862846126243383171444315763196723155942996035046465149134516130355292843499909316920019559456000 * C ^ 162 * D ^ 47 +
      71739152622364172767053712325942553711428489760971431185902558915944927090876346005707455735846144000 * C ^ 163 * D ^ 46 +
      17905522679941780579880198066414193349512038118171280236916037370137331969960097652224919465620096000 * C ^ 164 * D ^ 45 +
      3676659034387662639221254547802347502284633081554766740762037429582869955548639576736731673191680000 * C ^ 165 * D ^ 44 +
      579607648452453158113635137517233312564713399879460258568188923793072041056366095817995181614592000 * C ^ 166 * D ^ 43 +
      56582487118106926970488729266354297955368780151368434783602657646064989726943831878069766042624000 * C ^ 167 * D ^ 42 +
      140816215604699810695762910524099298449116643558789223552246140082903548924793498539931873280000 * C ^ 168 * D ^ 41 +
      32187451539740667634297212563019859671877780654841924380600417705508493545357575190257090560000 * C ^ 169 * D ^ 40 +
      884459983891487782006890960181741613844917473560792691021786501892302996133524613227769413632000 * C ^ 170 * D ^ 39 +
      567811641677284114973489333737761601386737590047939405178018035315618709208847621143049437184000 * C ^ 171 * D ^ 38 +
      225581035079826403663116758394362943684911504022835980496991233527079563959905606175459180544000 * C ^ 172 * D ^ 37 +
      68829213456835741518542424480720735208056262065818569921626058264833885311297309675705204736000 * C ^ 173 * D ^ 36 +
      17309769431245274664427873327504278478711303954445731500467030938131178499315577145811533824000 * C ^ 174 * D ^ 35 +
      3688490854144015233390391509333083396590156362368170291456324090433494758018704254393909248000 * C ^ 175 * D ^ 34 +
      670638154561738425437268441857822100591409369586191975414104190896182968678135445690253312000 * C ^ 176 * D ^ 33 +
      103128088097318608116858661072214900928253687939470887570097111110577604595206033549295616000 * C ^ 177 * D ^ 32 +
      13022704737923470859885259268091627638992765541310703439832147501410756900440175697461248000 * C ^ 178 * D ^ 31 +
      1255539277771890037396873791978124011342312487714669908214311475931872914824221987700736000 * C ^ 179 * D ^ 30 +
      74157383231538254010598935994837829364642083902521742407717973011957557696899974168576000 * C ^ 180 * D ^ 29 +
      30369650041264210463448557389513985386231751309249834155582349107288314848747716608000 * C ^ 181 * D ^ 28 +
      4187044869349470530894403549115487922210873371949972981121192062161317340972580864000 * C ^ 182 * D ^ 27 +
      244547207145414904480904685045944394012681993295964812984700833637265101830320291840000 * C ^ 183 * D ^ 26 +
      91122820547990232719918440035406383594480418492805305686032939655665973389017743360000 * C ^ 184 * D ^ 25 +
      20565166418032847873867767797408706549170568127692215710793367868387158670192934912000 * C ^ 185 * D ^ 24 +
      3485281154094090891348204404255993244108134992853495883895663814630950383252406272000 * C ^ 186 * D ^ 23 +
      474055541446199719820196028005377038883531096746932012926077702333521492537507840000 * C ^ 187 * D ^ 22 +
      52860675438329079174288422371306651997238344958682165942760562537968951082614784000 * C ^ 188 * D ^ 21 +
      4816520542679143124309545971251832379106910861737759386962553042865508675747840000 * C ^ 189 * D ^ 20 +
      348778971715111564279849340315917153928780653542385324122586886986220219400192000 * C ^ 190 * D ^ 19 +
      18653161989168547830721131343054674874729635925512545876298518445151607586816000 * C ^ 191 * D ^ 18 +
      589805338712376711809768590417702033105346564761858181395015691998284742656000 * C ^ 192 * D ^ 17 +
      37326728812920124997909592810959895823482079893410437862706664603385856000 * C ^ 193 * D ^ 16 +
      2463497764904625939769687224278370274824553783652530340628882077515776000 * C ^ 194 * D ^ 15 +
      236139142327699297292047612033873568967923364265798418049458697758834688000 * C ^ 195 * D ^ 14 +
      39692235500416336107990454137401654619827538198276205809286437327077376000 * C ^ 196 * D ^ 13 +
      3807477185148327710959066210287672959345796482719638945197472104841216000 * C ^ 197 * D ^ 12 +
      255118779982961713441052734521775037608982950449606499550458942586880000 * C ^ 198 * D ^ 11 +
      12423657071834686766514791295645632872349546437264767761149826433024000 * C ^ 199 * D ^ 10 +
      421003726388244940910519470621476034544298469215916677200640737280000 * C ^ 200 * D ^ 9 +
      8041260834013780740652965082676282033377739023749730366509809664000 * C ^ 201 * D ^ 8 +
      51237279513895436811565479871273463299362175807077186797568000 * C ^ 202 * D ^ 7 +
      1338645977894652987370267996785220315100860061020198010880000 * C ^ 203 * D ^ 6 +
      482755309992215981069564528868110761355891098819863389405184000 * C ^ 204 * D ^ 5 +
      33429510249378978642016429975508248690751893352827368505344000 * C ^ 205 * D ^ 4 +
      1002826371651522996601389333936011032242446232475618246656000 * C ^ 206 * D ^ 3 +
      12135933893220225133480237622490245316801828338773524480000 * C ^ 207 * D ^ 2 +
      958151374612723708504354989445682090218409164800000 * C ^ 208 * D +
      5708045792591751811057460605191116826869760000000 * C ^ 209 := by
    dsimp only [T2, T3]; unfold P_F4 Q_F; ring
  rw [hid]; positivity

theorem phiF4_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    phiF4 (2 * C) D + phiF4 (2 * C) (C + D) ≤ rhoEO4 * phiF4 C D := by
  have hC : 0 < C := lt_of_lt_of_le hD hCD
  have h := phiF4_contract hC hD
  have h3 := (phiF4_pos (show (0 : ℝ) < 2 * D by positivity) (show (0 : ℝ) < C + D by positivity)).le
  unfold rhoEO4; unfold rhoF4 at h; linarith

theorem phiF4_11_le : phiF4 1 1 ≤ 83711161 / 10000000 := by
  unfold phiF4 P_F4 Q_F; norm_num

theorem phiF4_21_le : phiF4 2 1 ≤ 382969 / 156250 := by
  unfold phiF4 P_F4 Q_F
  have h1 : P_F4 2 1 / (10000000 * (2 : ℝ) ^ 2 * 1 ^ 2 * Real.sqrt (2 * 1) * (2 + 1) ^ 45 * Q_F 2 1) =
      (P_F4 2 1 / (10000000 * 4 * 2954312706550833698643 * Q_F 2 1)) * (1 / Real.sqrt 2) := by
    rw [mul_one]; unfold P_F4 Q_F; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; ring
  unfold P_F4 Q_F at h1
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left inv_sqrt_two_le (by positivity : (0 : ℝ) ≤ (10000020 * 1 ^ 48 + 1223591101 * 2 * 1 ^ 47 + 23505948562 * 2 ^ 2 * 1 ^ 46 + 786164744899 * 2 ^ 3 * 1 ^ 45 + 4337059626195 * 2 ^ 4 * 1 ^ 44 + 112780527507555 * 2 ^ 5 * 1 ^ 43 + 484283345248635 * 2 ^ 6 * 1 ^ 42 + 3344851522602918 * 2 ^ 7 * 1 ^ 41 + 38649774446962168 * 2 ^ 8 * 1 ^ 40 + 37645766891383192 * 2 ^ 9 * 1 ^ 39 + 542958778383558208 * 2 ^ 10 * 1 ^ 38 + 2796112402604715008 * 2 ^ 11 * 1 ^ 37 + 1763951528256000512 * 2 ^ 12 * 1 ^ 36 + 16189508143727820800 * 2 ^ 13 * 1 ^ 35 + 85298532280323244032 * 2 ^ 14 * 1 ^ 34 + 30122864559448625152 * 2 ^ 15 * 1 ^ 33 + 109003425112792547328 * 2 ^ 16 * 1 ^ 32 + 1083527116071935541248 * 2 ^ 17 * 1 ^ 31 + 213074398307784294400 * 2 ^ 18 * 1 ^ 30 + 340935408740653662208 * 2 ^ 19 * 1 ^ 29 + 4191122257938346934272 * 2 ^ 20 * 1 ^ 28 + 2492752471115202822144 * 2 ^ 21 * 1 ^ 27 + 829340357915958312960 * 2 ^ 22 * 1 ^ 26 + 3957738640277779251200 * 2 ^ 23 * 1 ^ 25 + 8736464955530536812544 * 2 ^ 24 * 1 ^ 24 + 940808566087128842240 * 2 ^ 25 * 1 ^ 23 + 829340357915958312960 * 2 ^ 26 * 1 ^ 22 + 6875774358747301806080 * 2 ^ 27 * 1 ^ 21 + 1735080973400483561472 * 2 ^ 28 * 1 ^ 20 + 340935408740653662208 * 2 ^ 29 * 1 ^ 19 + 1128705709131658035200 * 2 ^ 30 * 1 ^ 18 + 1128739740753216012288 * 2 ^ 31 * 1 ^ 17 + 63487716955169947648 * 2 ^ 32 * 1 ^ 16 + 32773721202021400576 * 2 ^ 33 * 1 ^ 15 + 164005601779825311744 * 2 ^ 34 * 1 ^ 14 + 5042141989623810048 * 2 ^ 35 * 1 ^ 13 + 1763951528256000512 * 2 ^ 36 * 1 ^ 12 + 6119360669662539776 * 2 ^ 37 * 1 ^ 11 + 441211546790368960 * 2 ^ 38 * 1 ^ 10 + 37645766891383192 * 2 ^ 39 * 1 ^ 9 + 80900759837460544 * 2 ^ 40 * 1 ^ 8 + 3775295125952847 * 2 ^ 41 * 1 ^ 7 + 670023812589514 * 2 ^ 42 * 1 ^ 6 + 252323760722657 * 2 ^ 43 * 1 ^ 5 + 3160206320400 * 2 ^ 44 * 1 ^ 4 + 1697356876546 * 2 ^ 45 * 1 ^ 3 + 43121179769 * 2 ^ 46 * 1 ^ 2 + 2491012967 * 2 ^ 47 * 1 + 27524549 * 2 ^ 48) / (10000000 * 4 * 2954312706550833698643 * (1 ^ 2 + 10 * 2 * 1 + 2 ^ 2)))
  exact h2.trans (by norm_num)

def P_F5 (C D : ℝ) : ℝ :=
  10010 * D ^ 8 + 259360 * C * D ^ 7 + 1408260 * C ^ 2 * D ^ 6 + 4135432 * C ^ 3 * D ^ 5 +
  5982200 * C ^ 4 * D ^ 4 + 6195616 * C ^ 5 * D ^ 3 + 2877280 * C ^ 6 * D ^ 2 + 666200 * C ^ 7 * D +
  34183 * C ^ 8

def phiF5 (C D : ℝ) : ℝ :=
  P_F5 C D / (10000 * C ^ 3 * D ^ 3 * (C + D) ^ 5 * Q_F C D)

def rhoF5 : ℝ := 14331 / 50000
def rhoEO5 : ℝ := 25523 / 100000

theorem phiF5_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF5 C D := by
  unfold phiF5 P_F5 Q_F; positivity

theorem phiF5_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (C + D) / (C ^ 3 * D ^ 3) ≤ phiF5 C D := by
  unfold phiF5
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hden : 0 < 10000 * C ^ 3 * D ^ 3 * (C + D) ^ 5 * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hid : P_F5 C D * (C ^ 3 * D ^ 3) - (C + D) * (10000 * C ^ 3 * D ^ 3 * (C + D) ^ 5 * Q_F C D) =
      (C ^ 3 * D ^ 3) * (
      10 * D ^ 8 + 99360 * C * D ^ 7 + 648260 * C ^ 2 * D ^ 6 + 2375432 * C ^ 3 * D ^ 5 +
      3682200 * C ^ 4 * D ^ 4 + 4435616 * C ^ 5 * D ^ 3 + 2117280 * C ^ 6 * D ^ 2 +
      506200 * C ^ 7 * D + 24183 * C ^ 8) := by
    unfold P_F5 Q_F; ring
  have hnn : 0 ≤ P_F5 C D * (C ^ 3 * D ^ 3) - (C + D) * (10000 * C ^ 3 * D ^ 3 * (C + D) ^ 5 * Q_F C D) := by
    rw [hid]; positivity
  linarith

theorem phiF5_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF5 (2 * C) D + phiF5 (2 * C) (C + D) + phiF5 (2 * D) (C + D) ≤ rhoF5 * phiF5 C D := by
  unfold phiF5 rhoF5
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  set M := 50000 * 10000 * 8 * C ^ 3 * D ^ 3 * (C + D) ^ 8 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 *
      Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((14331 / 50000 : ℝ) * (P_F5 C D / (10000 * C ^ 3 * D ^ 3 * (C + D) ^ 5 * Q_F C D)) -
      (P_F5 (2 * C) D / (10000 * (2 * C) ^ 3 * D ^ 3 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F5 (2 * C) (C + D) / (10000 * (2 * C) ^ 3 * (C + D) ^ 3 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)) +
       P_F5 (2 * D) (C + D) / (10000 * (2 * D) ^ 3 * (C + D) ^ 3 * (C + 3 * D) ^ 5 * Q_F (2 * D) (C + D)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((14331 / 50000 : ℝ) * (P_F5 C D / (10000 * C ^ 3 * D ^ 3 * (C + D) ^ 5 * Q_F C D)) -
      (P_F5 (2 * C) D / (10000 * (2 * C) ^ 3 * D ^ 3 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F5 (2 * C) (C + D) / (10000 * (2 * C) ^ 3 * (C + D) ^ 3 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)) +
       P_F5 (2 * D) (C + D) / (10000 * (2 * D) ^ 3 * (C + D) ^ 3 * (C + 3 * D) ^ 5 * Q_F (2 * D) (C + D)))) =
      (C + D) ^ 3 * (
        14331 * 8 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F5 C D
        - 50000 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F5 (2 * C) D
                + (C + D) ^ 2 * D ^ 3 * (2 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * P_F5 (2 * C) (C + D)
                + (C + D) ^ 2 * C ^ 3 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F5 (2 * D) (C + D))) := by
    dsimp only [M]
    generalize Q_F C D = q0 at hQ0 ⊢
    generalize Q_F (2 * C) D = qe at hQE ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 ⊢
    generalize Q_F (2 * D) (C + D) = qo1 at hQO1 ⊢
    field_simp
    ring
  rw [hclear]
  have hid : (C + D) ^ 3 * (
        14331 * 8 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F5 C D
        - 50000 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F5 (2 * C) D
                + (C + D) ^ 2 * D ^ 3 * (2 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * P_F5 (2 * C) (C + D)
                + (C + D) ^ 2 * C ^ 3 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F5 (2 * D) (C + D))) =
      890755866000 * D ^ 32 + 27436933468080 * C * D ^ 31 + 190782169477920 * C ^ 2 * D ^ 30 +
      39250272391360 * C ^ 3 * D ^ 29 + 4662136647258016 * C ^ 4 * D ^ 28 +
      112249497516329568 * C ^ 5 * D ^ 27 + 657855150090156896 * C ^ 6 * D ^ 26 +
      1283662121541523040 * C ^ 7 * D ^ 25 + 2300956511198901688 * C ^ 8 * D ^ 24 +
      50299213066622635496 * C ^ 9 * D ^ 23 + 409718459410531215312 * C ^ 10 * D ^ 22 +
      1695767621887547121984 * C ^ 11 * D ^ 21 + 4227748017770321607040 * C ^ 12 * D ^ 20 +
      6490069867863089593024 * C ^ 13 * D ^ 19 + 5483365932745455656672 * C ^ 14 * D ^ 18 +
      1595961913950016268768 * C ^ 15 * D ^ 17 + 2120175644188028317376 * C ^ 16 * D ^ 16 +
      13695748048438257517760 * C ^ 17 * D ^ 15 + 30399241074475852830304 * C ^ 18 * D ^ 14 +
      37418474922514755920992 * C ^ 19 * D ^ 13 + 28836688964898332291168 * C ^ 20 * D ^ 12 +
      13785637467326590959136 * C ^ 21 * D ^ 11 + 3478225855421820679360 * C ^ 22 * D ^ 10 +
      155489291018096780864 * C ^ 23 * D ^ 9 + 51783456696353120696 * C ^ 24 * D ^ 8 +
      237598233595093539560 * C ^ 25 * D ^ 7 + 161904013532604906160 * C ^ 26 * D ^ 6 +
      54950383051611789600 * C ^ 27 * D ^ 5 + 10652860799053044416 * C ^ 28 * D ^ 4 +
      1125102089171682176 * C ^ 29 * D ^ 3 + 50108719710802176 * C ^ 30 * D ^ 2 +
      11187113928192 * C ^ 31 * D + 165305318400 * C ^ 32 := by
    unfold P_F5 Q_F; ring
  rw [hid]; positivity

theorem phiF5_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    phiF5 (2 * C) D + phiF5 (2 * C) (C + D) ≤ rhoEO5 * phiF5 C D := by
  have hC : 0 < C := lt_of_lt_of_le hD hCD
  unfold phiF5 rhoEO5
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  rw [h31]
  set M := 100000 * 10000 * 8 * C ^ 3 * D ^ 3 * (C + D) ^ 5 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 *
      Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D)
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((25523 / 100000 : ℝ) * (P_F5 C D / (10000 * C ^ 3 * D ^ 3 * (C + D) ^ 5 * Q_F C D)) -
      (P_F5 (2 * C) D / (10000 * (2 * C) ^ 3 * D ^ 3 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F5 (2 * C) (C + D) / (10000 * (2 * C) ^ 3 * (C + D) ^ 3 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((25523 / 100000 : ℝ) * (P_F5 C D / (10000 * C ^ 3 * D ^ 3 * (C + D) ^ 5 * Q_F C D)) -
      (P_F5 (2 * C) D / (10000 * (2 * C) ^ 3 * D ^ 3 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F5 (2 * C) (C + D) / (10000 * (2 * C) ^ 3 * (C + D) ^ 3 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)))) =
      (
        25523 * 8 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F5 C D
        - 100000 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * P_F5 (2 * C) D
                + (C + D) ^ 2 * D ^ 3 * (2 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * P_F5 (2 * C) (C + D))) := by
    dsimp only [M]
    generalize Q_F C D = q0 at hQ0 ⊢
    generalize Q_F (2 * C) D = qe at hQE ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 ⊢
    field_simp
    ring
  rw [hclear]
  set t := C - D
  have ht : 0 ≤ t := sub_nonneg.mpr hCD
  have hCeq : C = t + D := by dsimp [t]; ring
  rw [hCeq]
  have hid : (
        25523 * 8 * (2 * (t + D) + D) ^ 5 * (3 * (t + D) + D) ^ 5 *
          Q_F (2 * (t + D)) D * Q_F (2 * (t + D)) (t + D + D) * P_F5 (t + D) D
        - 100000 * ((t + D + D) ^ 5 * (3 * (t + D) + D) ^ 5 * Q_F (t + D) D * Q_F (2 * (t + D)) (t + D + D) * P_F5 (2 * (t + D)) D
                + (t + D + D) ^ 2 * D ^ 3 * (2 * (t + D) + D) ^ 5 * Q_F (t + D) D * Q_F (2 * (t + D)) D * P_F5 (2 * (t + D)) (t + D + D))) =
      43478957496729600 * D ^ 22 + 131916426466287255552 * t * D ^ 21 +
      1761771603410212429824 * t ^ 2 * D ^ 20 + 11133765871198521083904 * t ^ 3 * D ^ 19 +
      44205378060511982195200 * t ^ 4 * D ^ 18 + 123600382043508857232000 * t ^ 5 * D ^ 17 +
      258596557485032088522720 * t ^ 6 * D ^ 16 + 419907834521468782894648 * t ^ 7 * D ^ 15 +
      541710104672906716815664 * t ^ 8 * D ^ 14 + 563724334057630298486048 * t ^ 9 * D ^ 13 +
      477770342459809996862528 * t ^ 10 * D ^ 12 + 331550829798703734220016 * t ^ 11 * D ^ 11 +
      188739998766750488614176 * t ^ 12 * D ^ 10 + 88019080269169571391072 * t ^ 13 * D ^ 9 +
      33473044359909269541408 * t ^ 14 * D ^ 8 + 10294776685485908990888 * t ^ 15 * D ^ 7 +
      2527334129578106679696 * t ^ 16 * D ^ 6 + 485416489712531270432 * t ^ 17 * D ^ 5 +
      70670409141072873280 * t ^ 18 * D ^ 4 + 7394995969755635584 * t ^ 19 * D ^ 3 +
      503286248156154624 * t ^ 20 * D ^ 2 + 17664154949223936 * t ^ 21 * D +
      111213652147200 * t ^ 22 := by
    unfold P_F5 Q_F; ring
  rw [hid]; positivity

theorem phiF5_11_le : phiF5 1 1 ≤ 21568541 / 3840000 := by
  unfold phiF5 P_F5 Q_F; norm_num

theorem phiF5_21_le : phiF5 2 1 ≤ 305695253 / 243000000 := by
  unfold phiF5 P_F5 Q_F; norm_num

def P_F7 (C D : ℝ) : ℝ :=
  10010 * D ^ 8 + 232536 * C * D ^ 7 + 1269436 * C ^ 2 * D ^ 6 + 3919384 * C ^ 3 * D ^ 5 +
  6069770 * C ^ 4 * D ^ 4 + 7122248 * C ^ 5 * D ^ 3 + 3575796 * C ^ 6 * D ^ 2 + 856032 * C ^ 7 * D +
  49595 * C ^ 8

def phiF7 (C D : ℝ) : ℝ :=
  P_F7 C D / (10000 * C ^ 4 * D ^ 4 * (C + D) ^ 5 * Q_F C D)

def rhoF7 : ℝ := 13763 / 100000
def rhoEO7 : ℝ := 6487 / 50000

theorem phiF7_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF7 C D := by
  unfold phiF7 P_F7 Q_F; positivity

theorem phiF7_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (C + D) / (C ^ 4 * D ^ 4) ≤ phiF7 C D := by
  unfold phiF7
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hden : 0 < 10000 * C ^ 4 * D ^ 4 * (C + D) ^ 5 * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hid : P_F7 C D * (C ^ 4 * D ^ 4) - (C + D) * (10000 * C ^ 4 * D ^ 4 * (C + D) ^ 5 * Q_F C D) =
      (C ^ 4 * D ^ 4) * (
      10 * D ^ 8 + 72536 * C * D ^ 7 + 509436 * C ^ 2 * D ^ 6 + 2159384 * C ^ 3 * D ^ 5 +
      3769770 * C ^ 4 * D ^ 4 + 5362248 * C ^ 5 * D ^ 3 + 2815796 * C ^ 6 * D ^ 2 +
      696032 * C ^ 7 * D + 39595 * C ^ 8) := by
    unfold P_F7 Q_F; ring
  have hnn : 0 ≤ P_F7 C D * (C ^ 4 * D ^ 4) - (C + D) * (10000 * C ^ 4 * D ^ 4 * (C + D) ^ 5 * Q_F C D) := by
    rw [hid]; positivity
  linarith

theorem phiF7_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF7 (2 * C) D + phiF7 (2 * C) (C + D) + phiF7 (2 * D) (C + D) ≤ rhoF7 * phiF7 C D := by
  unfold phiF7 rhoF7
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  set M := 100000 * 10000 * 16 * C ^ 4 * D ^ 4 * (C + D) ^ 8 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 *
      Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((13763 / 100000 : ℝ) * (P_F7 C D / (10000 * C ^ 4 * D ^ 4 * (C + D) ^ 5 * Q_F C D)) -
      (P_F7 (2 * C) D / (10000 * (2 * C) ^ 4 * D ^ 4 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F7 (2 * C) (C + D) / (10000 * (2 * C) ^ 4 * (C + D) ^ 4 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)) +
       P_F7 (2 * D) (C + D) / (10000 * (2 * D) ^ 4 * (C + D) ^ 4 * (C + 3 * D) ^ 5 * Q_F (2 * D) (C + D)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((13763 / 100000 : ℝ) * (P_F7 C D / (10000 * C ^ 4 * D ^ 4 * (C + D) ^ 5 * Q_F C D)) -
      (P_F7 (2 * C) D / (10000 * (2 * C) ^ 4 * D ^ 4 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F7 (2 * C) (C + D) / (10000 * (2 * C) ^ 4 * (C + D) ^ 4 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)) +
       P_F7 (2 * D) (C + D) / (10000 * (2 * D) ^ 4 * (C + D) ^ 4 * (C + 3 * D) ^ 5 * Q_F (2 * D) (C + D)))) =
      (C + D) ^ 3 * (
        13763 * 16 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F7 C D
        - 100000 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F7 (2 * C) D
                + (C + D) * D ^ 4 * (2 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * P_F7 (2 * C) (C + D)
                + (C + D) * C ^ 4 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F7 (2 * D) (C + D))) := by
    dsimp only [M]
    generalize Q_F C D = q0 at hQ0 ⊢
    generalize Q_F (2 * C) D = qe at hQE ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 ⊢
    generalize Q_F (2 * D) (C + D) = qo1 at hQO1 ⊢
    field_simp
    ring
  rw [hclear]
  have hid : (C + D) ^ 3 * (
        13763 * 16 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F7 C D
        - 100000 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F7 (2 * C) D
                + (C + D) * D ^ 4 * (2 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * P_F7 (2 * C) (C + D)
                + (C + D) * C ^ 4 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F7 (2 * D) (C + D))) =
      1228863636000 * D ^ 32 + 35841152069280 * C * D ^ 31 + 211267165932288 * C ^ 2 * D ^ 30 +
      144133743995712 * C ^ 3 * D ^ 29 + 16191114788602400 * C ^ 4 * D ^ 28 +
      228544397456271968 * C ^ 5 * D ^ 27 + 1041962104854596480 * C ^ 6 * D ^ 26 +
      1516795476965241536 * C ^ 7 * D ^ 25 + 8189655922122849136 * C ^ 8 * D ^ 24 +
      144280647777802949648 * C ^ 9 * D ^ 23 + 997204953963953527584 * C ^ 10 * D ^ 22 +
      3807220700266608334464 * C ^ 11 * D ^ 21 + 9063257877888292046016 * C ^ 12 * D ^ 20 +
      13622378520905337576640 * C ^ 13 * D ^ 19 + 12059800000234573350080 * C ^ 14 * D ^ 18 +
      6502704901108201213248 * C ^ 15 * D ^ 17 + 11978371325050262456448 * C ^ 16 * D ^ 16 +
      39435193289884848576832 * C ^ 17 * D ^ 15 + 73475054112582432157184 * C ^ 18 * D ^ 14 +
      83867674695329884845056 * C ^ 19 * D ^ 13 + 61976328328681332642592 * C ^ 20 * D ^ 12 +
      29093635205294618004064 * C ^ 21 * D ^ 11 + 7663948533259352307648 * C ^ 22 * D ^ 10 +
      761268775444455821568 * C ^ 23 * D ^ 9 + 258151448097574202480 * C ^ 24 * D ^ 8 +
      442666139914732777360 * C ^ 25 * D ^ 7 + 269958840113858367968 * C ^ 26 * D ^ 6 +
      87532457630872585536 * C ^ 27 * D ^ 5 + 16650660005775430528 * C ^ 28 * D ^ 4 +
      1751329229606615808 * C ^ 29 * D ^ 3 + 78143191940602368 * C ^ 30 * D ^ 2 +
      63016230804480 * C ^ 31 * D + 945374976000 * C ^ 32 := by
    unfold P_F7 Q_F; ring
  rw [hid]; positivity

theorem phiF7_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    phiF7 (2 * C) D + phiF7 (2 * C) (C + D) ≤ rhoEO7 * phiF7 C D := by
  have hC : 0 < C := lt_of_lt_of_le hD hCD
  unfold phiF7 rhoEO7
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  rw [h31]
  set M := 50000 * 10000 * 16 * C ^ 4 * D ^ 4 * (C + D) ^ 5 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 *
      Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D)
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((6487 / 50000 : ℝ) * (P_F7 C D / (10000 * C ^ 4 * D ^ 4 * (C + D) ^ 5 * Q_F C D)) -
      (P_F7 (2 * C) D / (10000 * (2 * C) ^ 4 * D ^ 4 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F7 (2 * C) (C + D) / (10000 * (2 * C) ^ 4 * (C + D) ^ 4 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((6487 / 50000 : ℝ) * (P_F7 C D / (10000 * C ^ 4 * D ^ 4 * (C + D) ^ 5 * Q_F C D)) -
      (P_F7 (2 * C) D / (10000 * (2 * C) ^ 4 * D ^ 4 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F7 (2 * C) (C + D) / (10000 * (2 * C) ^ 4 * (C + D) ^ 4 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)))) =
      (
        6487 * 16 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F7 C D
        - 50000 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * P_F7 (2 * C) D
                + (C + D) * D ^ 4 * (2 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * P_F7 (2 * C) (C + D))) := by
    dsimp only [M]
    generalize Q_F C D = q0 at hQ0 ⊢
    generalize Q_F (2 * C) D = qe at hQE ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 ⊢
    field_simp
    ring
  rw [hclear]
  set t := C - D
  have ht : 0 ≤ t := sub_nonneg.mpr hCD
  have hCeq : C = t + D := by dsimp [t]; ring
  rw [hCeq]
  have hid : (
        6487 * 16 * (2 * (t + D) + D) ^ 5 * (3 * (t + D) + D) ^ 5 *
          Q_F (2 * (t + D)) D * Q_F (2 * (t + D)) (t + D + D) * P_F7 (t + D) D
        - 50000 * ((t + D + D) ^ 5 * (3 * (t + D) + D) ^ 5 * Q_F (t + D) D * Q_F (2 * (t + D)) (t + D + D) * P_F7 (2 * (t + D)) D
                + (t + D + D) * D ^ 4 * (2 * (t + D) + D) ^ 5 * Q_F (t + D) D * Q_F (2 * (t + D)) D * P_F7 (2 * (t + D)) (t + D + D))) =
      24345914255769600 * D ^ 22 + 48585572541829988352 * t * D ^ 21 +
      662340416120453259264 * t ^ 2 * D ^ 20 + 4277728578677673713664 * t ^ 3 * D ^ 19 +
      17366261631610278063104 * t ^ 4 * D ^ 18 + 49666096636804719770368 * t ^ 5 * D ^ 17 +
      106313171885089522560576 * t ^ 6 * D ^ 16 + 176658571524512303580176 * t ^ 7 * D ^ 15 +
      233258238892371521117728 * t ^ 8 * D ^ 14 + 248473303584030834336448 * t ^ 9 * D ^ 13 +
      215579027846644585641152 * t ^ 10 * D ^ 12 + 153149446872696029018400 * t ^ 11 * D ^ 11 +
      89242977014243140453184 * t ^ 12 * D ^ 10 + 42594171510955116385856 * t ^ 13 * D ^ 9 +
      16572634199681784714336 * t ^ 14 * D ^ 8 + 5212418341923043635408 * t ^ 15 * D ^ 7 +
      1307980324291484020512 * t ^ 16 * D ^ 6 + 256746747341060851776 * t ^ 17 * D ^ 5 +
      38248379849747610752 * t ^ 18 * D ^ 4 + 4117832659202787072 * t ^ 19 * D ^ 3 +
      293689417689994752 * t ^ 20 * D ^ 2 + 11569331364203520 * t ^ 21 * D +
      146238753024000 * t ^ 22 := by
    unfold P_F7 Q_F; ring
  rw [hid]; positivity

theorem phiF7_11_le : phiF7 1 1 ≤ 23104807 / 3840000 := by
  unfold phiF7 P_F7 Q_F; norm_num

theorem phiF7_21_le : phiF7 2 1 ≤ 356527757 / 486000000 := by
  unfold phiF7 P_F7 Q_F; norm_num

def P_F9 (C D : ℝ) : ℝ :=
  10010 * D ^ 8 + 219536 * C * D ^ 7 + 1269464 * C ^ 2 * D ^ 6 + 3992744 * C ^ 3 * D ^ 5 +
  6909490 * C ^ 4 * D ^ 4 + 8097040 * C ^ 5 * D ^ 3 + 4320092 * C ^ 6 * D ^ 2 + 1040000 * C ^ 7 * D +
  63646 * C ^ 8

def phiF9 (C D : ℝ) : ℝ :=
  P_F9 C D / (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D)

def rhoF9 : ℝ := 6743 / 100000
def rhoEO9 : ℝ := 409 / 6250

theorem phiF9_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF9 C D := by
  unfold phiF9 P_F9 Q_F; positivity

theorem phiF9_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (C + D) / (C ^ 5 * D ^ 5) ≤ phiF9 C D := by
  unfold phiF9
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hden : 0 < 10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hid : P_F9 C D * (C ^ 5 * D ^ 5) - (C + D) * (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D) =
      (C ^ 5 * D ^ 5) * (
      10 * D ^ 8 + 59536 * C * D ^ 7 + 509464 * C ^ 2 * D ^ 6 + 2232744 * C ^ 3 * D ^ 5 +
      4609490 * C ^ 4 * D ^ 4 + 6337040 * C ^ 5 * D ^ 3 + 3560092 * C ^ 6 * D ^ 2 +
      880000 * C ^ 7 * D + 53646 * C ^ 8) := by
    unfold P_F9 Q_F; ring
  have hnn : 0 ≤ P_F9 C D * (C ^ 5 * D ^ 5) - (C + D) * (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D) := by
    rw [hid]; positivity
  linarith

theorem phiF9_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF9 (2 * C) D + phiF9 (2 * C) (C + D) + phiF9 (2 * D) (C + D) ≤ rhoF9 * phiF9 C D := by
  unfold phiF9 rhoF9
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  set M := 100000 * 10000 * 32 * C ^ 5 * D ^ 5 * (C + D) ^ 8 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 *
      Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((6743 / 100000 : ℝ) * (P_F9 C D / (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D)) -
      (P_F9 (2 * C) D / (10000 * (2 * C) ^ 5 * D ^ 5 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F9 (2 * C) (C + D) / (10000 * (2 * C) ^ 5 * (C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)) +
       P_F9 (2 * D) (C + D) / (10000 * (2 * D) ^ 5 * (C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * D) (C + D)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((6743 / 100000 : ℝ) * (P_F9 C D / (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D)) -
      (P_F9 (2 * C) D / (10000 * (2 * C) ^ 5 * D ^ 5 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F9 (2 * C) (C + D) / (10000 * (2 * C) ^ 5 * (C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)) +
       P_F9 (2 * D) (C + D) / (10000 * (2 * D) ^ 5 * (C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * D) (C + D)))) =
      (C + D) ^ 3 * (
        6743 * 32 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F9 C D
        - 100000 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F9 (2 * C) D
                + D ^ 5 * (2 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * P_F9 (2 * C) (C + D)
                + C ^ 5 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F9 (2 * D) (C + D))) := by
    dsimp only [M]
    generalize Q_F C D = q0 at hQ0 ⊢
    generalize Q_F (2 * C) D = qe at hQE ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 ⊢
    generalize Q_F (2 * D) (C + D) = qo1 at hQO1 ⊢
    field_simp
    ring
  rw [hclear]
  have hid : (C + D) ^ 3 * (
        6743 * 32 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F9 C D
        - 100000 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F9 (2 * C) D
                + D ^ 5 * (2 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * P_F9 (2 * C) (C + D)
                + C ^ 5 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F9 (2 * D) (C + D))) =
      959350392000 * D ^ 32 + 30658137716160 * C * D ^ 31 + 245011888043136 * C ^ 2 * D ^ 30 +
      402885230516352 * C ^ 3 * D ^ 29 + 4470721472344704 * C ^ 4 * D ^ 28 +
      100086253447123200 * C ^ 5 * D ^ 27 + 725806552264568320 * C ^ 6 * D ^ 26 +
      3039386431471816576 * C ^ 7 * D ^ 25 + 16533277967157438976 * C ^ 8 * D ^ 24 +
      130424197744113350400 * C ^ 9 * D ^ 23 + 772092051273116571904 * C ^ 10 * D ^ 22 +
      2976292941696165105152 * C ^ 11 * D ^ 21 + 7580214000842347463424 * C ^ 12 * D ^ 20 +
      12866836888356243369984 * C ^ 13 * D ^ 19 + 14757540085362149166848 * C ^ 14 * D ^ 18 +
      14466986278120757834240 * C ^ 15 * D ^ 17 + 24398445549786786863808 * C ^ 16 * D ^ 16 +
      54333378127541422159296 * C ^ 17 * D ^ 15 + 89424573342981449290112 * C ^ 18 * D ^ 14 +
      99027298651968220489600 * C ^ 19 * D ^ 13 + 73620510111589075189888 * C ^ 20 * D ^ 12 +
      35817525817511382862080 * C ^ 21 * D ^ 11 + 10575733222725939968768 * C ^ 22 * D ^ 10 +
      1810679640951540621952 * C ^ 23 * D ^ 9 + 618520697853444714624 * C ^ 24 * D ^ 8 +
      541682271317111835520 * C ^ 25 * D ^ 7 + 277740743982821619968 * C ^ 26 * D ^ 6 +
      81269972826381422080 * C ^ 27 * D ^ 5 + 14225752221690802176 * C ^ 28 * D ^ 4 +
      1405459624775362560 * C ^ 29 * D ^ 3 + 60950251340550144 * C ^ 30 * D ^ 2 +
      158590353973248 * C ^ 31 * D + 2394460569600 * C ^ 32 := by
    unfold P_F9 Q_F; ring
  rw [hid]; positivity

theorem phiF9_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    phiF9 (2 * C) D + phiF9 (2 * C) (C + D) ≤ rhoEO9 * phiF9 C D := by
  have hC : 0 < C := lt_of_lt_of_le hD hCD
  unfold phiF9 rhoEO9
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  rw [h31]
  set M := 6250 * 10000 * 32 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 *
      Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D)
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((409 / 6250 : ℝ) * (P_F9 C D / (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D)) -
      (P_F9 (2 * C) D / (10000 * (2 * C) ^ 5 * D ^ 5 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F9 (2 * C) (C + D) / (10000 * (2 * C) ^ 5 * (C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((409 / 6250 : ℝ) * (P_F9 C D / (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D)) -
      (P_F9 (2 * C) D / (10000 * (2 * C) ^ 5 * D ^ 5 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F9 (2 * C) (C + D) / (10000 * (2 * C) ^ 5 * (C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)))) =
      (
        409 * 32 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F9 C D
        - 6250 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * P_F9 (2 * C) D
                + D ^ 5 * (2 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * P_F9 (2 * C) (C + D))) := by
    dsimp only [M]
    generalize Q_F C D = q0 at hQ0 ⊢
    generalize Q_F (2 * C) D = qe at hQE ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 ⊢
    field_simp
    ring
  rw [hclear]
  set t := C - D
  have ht : 0 ≤ t := sub_nonneg.mpr hCD
  have hCeq : C = t + D := by dsimp [t]; ring
  rw [hCeq]
  have hid : (
        409 * 32 * (2 * (t + D) + D) ^ 5 * (3 * (t + D) + D) ^ 5 *
          Q_F (2 * (t + D)) D * Q_F (2 * (t + D)) (t + D + D) * P_F9 (t + D) D
        - 6250 * ((t + D + D) ^ 5 * (3 * (t + D) + D) ^ 5 * Q_F (t + D) D * Q_F (2 * (t + D)) (t + D + D) * P_F9 (2 * (t + D)) D
                + D ^ 5 * (2 * (t + D) + D) ^ 5 * Q_F (t + D) D * Q_F (2 * (t + D)) D * P_F9 (2 * (t + D)) (t + D + D))) =
      13505470976102400 * D ^ 22 + 4791248972650303488 * t * D ^ 21 +
      65660845494765788160 * t ^ 2 * D ^ 20 + 431472323500440299520 * t ^ 3 * D ^ 19 +
      1788375702160415330560 * t ^ 4 * D ^ 18 + 5230609662753497637632 * t ^ 5 * D ^ 17 +
      11462440185029164930240 * t ^ 6 * D ^ 16 + 19514280875255876233664 * t ^ 7 * D ^ 15 +
      26413982480157866078576 * t ^ 8 * D ^ 14 + 28856488404935713615568 * t ^ 9 * D ^ 13 +
      25683867508034937051124 * t ^ 10 * D ^ 12 + 18720000906754109346344 * t ^ 11 * D ^ 11 +
      11190451386547198643104 * t ^ 12 * D ^ 10 + 5476721590803288758696 * t ^ 13 * D ^ 9 +
      2183223584555222410708 * t ^ 14 * D ^ 8 + 702592441241924908288 * t ^ 15 * D ^ 7 +
      180054286472901606464 * t ^ 16 * D ^ 6 + 36011327401522070272 * t ^ 17 * D ^ 5 +
      5454521388722945088 * t ^ 18 * D ^ 4 + 597059694348171264 * t ^ 19 * D ^ 3 +
      43629608105289216 * t ^ 20 * D ^ 2 + 1822707683149824 * t ^ 21 * D + 29100784204800 * t ^ 22 := by
    unfold P_F9 Q_F; ring
  rw [hid]; positivity

theorem phiF9_11_le : phiF9 1 1 ≤ 4320337 / 640000 := by
  unfold phiF9 P_F9 Q_F; norm_num

theorem phiF9_21_le : phiF9 2 1 ≤ 416512637 / 972000000 := by
  unfold phiF9 P_F9 Q_F; norm_num

def P_B6 (u v : ℝ) : ℝ :=
  10000002 * v ^ 32 + 759662952 * u * v ^ 31 + 15965361267 * u ^ 2 * v ^ 30 + 247339115043 * u ^ 3 * v ^ 29 +
  1951191022394 * u ^ 4 * v ^ 28 + 16542102918224 * u ^ 5 * v ^ 27 + 64933483024702 * u ^ 6 * v ^ 26 + 420160100167426 * u ^ 7 * v ^ 25 +
  805812429851440 * u ^ 8 * v ^ 24 + 5133445238470064 * u ^ 9 * v ^ 23 + 4232815904878340 * u ^ 10 * v ^ 22 + 32212222149449120 * u ^ 11 * v ^ 21 +
  12391293789129256 * u ^ 12 * v ^ 20 + 102734526172217792 * u ^ 13 * v ^ 19 + 35053662184448804 * u ^ 14 * v ^ 18 + 168159778018366848 * u ^ 15 * v ^ 17 +
  76469189214732368 * u ^ 16 * v ^ 16 + 152719380399547904 * u ^ 17 * v ^ 15 + 85355696379957824 * u ^ 18 * v ^ 14 + 85387057337588656 * u ^ 19 * v ^ 13 +
  47732214912733464 * u ^ 20 * v ^ 12 + 30064625923413632 * u ^ 21 * v ^ 11 + 14176504403571988 * u ^ 22 * v ^ 10 + 6243925796546189 * u ^ 23 * v ^ 9 +
  2247898411562818 * u ^ 24 * v ^ 8 + 698326152236405 * u ^ 25 * v ^ 7 + 178200880576173 * u ^ 26 * v ^ 6 + 37158849052301 * u ^ 27 * v ^ 5 +
  6096633720104 * u ^ 28 * v ^ 4 + 756007327761 * u ^ 29 * v ^ 3 + 65750659541 * u ^ 30 * v ^ 2 + 3543091728 * u ^ 31 * v +
  85119342 * u ^ 32

def psiB6 (u v : ℝ) : ℝ :=
  P_B6 u v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 31 * Q_B u v)

def rhoB6 : ℝ := 19755 / 100000

theorem psiB6_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB6 u v := by
  unfold psiB6 P_B6 Q_B; positivity

theorem psiB6_lower {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    1 / (u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v)) ≤ psiB6 u v := by
  unfold psiB6
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hs : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 31 * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hid : P_B6 u v * (u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v)) -
      1 * (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 31 * Q_B u v) =
      (u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v)) * (
      2 * v ^ 32 + 259662952 * u * v ^ 31 + 5595361267 * u ^ 2 * v ^ 30 +
      119139115043 * u ^ 3 * v ^ 29 + 856441022394 * u ^ 4 * v ^ 28 +
      9554842918224 * u ^ 5 * v ^ 27 + 29946433024702 * u ^ 6 * v ^ 26 +
      278196980167426 * u ^ 7 * v ^ 25 + 328247679851440 * u ^ 8 * v ^ 24 +
      3779072738470064 * u ^ 9 * v ^ 23 + 953877254878340 * u ^ 10 * v ^ 22 +
      25370803149449120 * u ^ 11 * v ^ 21 + 1239129256 * u ^ 12 * v ^ 20 +
      83145736672217792 * u ^ 13 * v ^ 19 + 7917600934448804 * u ^ 14 * v ^ 18 +
      135128870818366848 * u ^ 15 * v ^ 17 + 41083004964732368 * u ^ 16 * v ^ 16 +
      119334896499547904 * u ^ 17 * v ^ 15 + 57630340629957824 * u ^ 18 * v ^ 14 +
      65146942337588656 * u ^ 19 * v ^ 13 + 34776440262733464 * u ^ 20 * v ^ 12 +
      22820005423413632 * u ^ 21 * v ^ 11 + 10655644853571988 * u ^ 22 * v ^ 10 +
      4766839796546189 * u ^ 23 * v ^ 9 + 1717742161562818 * u ^ 24 * v ^ 8 +
      537430092236405 * u ^ 25 * v ^ 7 + 137550130576173 * u ^ 26 * v ^ 6 +
      28787129052301 * u ^ 27 * v ^ 5 + 4732183720104 * u ^ 28 * v ^ 4 +
      587507327761 * u ^ 29 * v ^ 3 + 51040659541 * u ^ 30 * v ^ 2 + 2743091728 * u ^ 31 * v +
      65119342 * u ^ 32) := by
    unfold P_B6 Q_B; ring
  have hnn : 0 ≤ P_B6 u v * (u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v)) -
      1 * (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 31 * Q_B u v) := by
    rw [hid]; positivity
  linarith

theorem psiB6_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB6 (2 * u) v + psiB6 (2 * u + v) v + psiB6 v (2 * u + v) ≤ rhoB6 * psiB6 u v := by
  unfold psiB6 rhoB6
  have hQ0 : 0 < Q_B u v := by unfold Q_B; positivity
  have hQE : 0 < Q_B (2 * u) v := by unfold Q_B; positivity
  have hQO0 : 0 < Q_B (2 * u + v) v := by unfold Q_B; positivity
  have hQO1 : 0 < Q_B v (2 * u + v) := by unfold Q_B; positivity
  have hP0 : 0 < P_B6 (2 * u) v := by unfold P_B6; positivity
  have hP1 : 0 < P_B6 (2 * u + v) v := by unfold P_B6; positivity
  have hP2 : 0 < P_B6 v (2 * u + v) := by unfold P_B6; positivity
  set TB : ℝ := 9 * v ^ 2 + 118 * u * v + 141 * u ^ 2
  have hTB : 0 < TB := by dsimp [TB]; positivity
  have hsuv : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2uv1 : 2 * u + v + v = 2 * (u + v) := by ring
  have h2uv2 : v + (2 * u + v) = 2 * (u + v) := by ring
  rw [h2uv1, h2uv2]
  have hE_le : P_B6 (2 * u) v / (10000000 * (2 * u) ^ 2 * v ^ 2 * Real.sqrt (2 * u * v) * (2 * u + v) ^ 31 * Q_B (2 * u) v) ≤
      (495 / 2800 : ℝ) * (P_B6 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 31 * Q_B (2 * u) v)) := by
    have hsr : Real.sqrt (2 * u * v) = Real.sqrt 2 * Real.sqrt (u * v) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    rw [hsr]
    have hlhs : P_B6 (2 * u) v / (10000000 * (2 * u) ^ 2 * v ^ 2 * (Real.sqrt 2 * Real.sqrt (u * v)) * (2 * u + v) ^ 31 * Q_B (2 * u) v) =
        (1 / Real.sqrt 2 / 4) * (P_B6 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 31 * Q_B (2 * u) v)) := by
      field_simp [hs2.ne', hsuv.ne', hu.ne', hv.ne', hQE.ne']; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right (by linarith [inv_sqrt_two_le]) (by positivity)
  have hsrO : Real.sqrt ((2 * u + v) * v) = Real.sqrt (u * v) / Real.sqrt (u / (2 * u + v)) := by
    rw [Real.sqrt_div hu.le, Real.sqrt_mul hu.le, Real.sqrt_mul (by positivity)]
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsS : Real.sqrt (2 * u + v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsu, hsv, hsS]
  have ham := sqrt_div_le_amgm hu (by positivity : 0 < 2 * u + v) hTB
  have hO0_le : P_B6 (2 * u + v) v / (10000000 * (2 * u + v) ^ 2 * v ^ 2 * Real.sqrt ((2 * u + v) * v) * (2 * (u + v)) ^ 31 * Q_B (2 * u + v) v) ≤
      (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 (2 * u + v) v /
        (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * (2 * (u + v)) ^ 31 * Q_B (2 * u + v) v)) := by
    rw [hsrO]
    have hlhs : P_B6 (2 * u + v) v / (10000000 * (2 * u + v) ^ 2 * v ^ 2 * (Real.sqrt (u * v) / Real.sqrt (u / (2 * u + v))) * (2 * (u + v)) ^ 31 * Q_B (2 * u + v) v) =
        Real.sqrt (u / (2 * u + v)) * (u ^ 2 * P_B6 (2 * u + v) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 2 * (2 * (u + v)) ^ 31 * Q_B (2 * u + v) v)) := by
      have hsR : Real.sqrt (u / (2 * u + v)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsuv.ne', hsR, hu.ne', hv.ne', hQO0.ne']
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right ham (by positivity)).trans_eq ?_
    field_simp [hu.ne', hv.ne', hsuv.ne', hTB.ne', hQO0.ne']; ring
  have hO1_le : P_B6 v (2 * u + v) / (10000000 * v ^ 2 * (2 * u + v) ^ 2 * Real.sqrt (v * (2 * u + v)) * (2 * (u + v)) ^ 31 * Q_B v (2 * u + v)) ≤
      (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 v (2 * u + v) /
        (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * (2 * (u + v)) ^ 31 * Q_B v (2 * u + v))) := by
    rw [mul_comm v (2 * u + v), hsrO]
    have hlhs : P_B6 v (2 * u + v) / (10000000 * v ^ 2 * (2 * u + v) ^ 2 * (Real.sqrt (u * v) / Real.sqrt (u / (2 * u + v))) * (2 * (u + v)) ^ 31 * Q_B v (2 * u + v)) =
        Real.sqrt (u / (2 * u + v)) * (u ^ 2 * P_B6 v (2 * u + v) / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 2 * (2 * (u + v)) ^ 31 * Q_B v (2 * u + v))) := by
      have hsR : Real.sqrt (u / (2 * u + v)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsuv.ne', hsR, hu.ne', hv.ne', hQO1.ne']
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right ham (by positivity)).trans_eq ?_
    field_simp [hu.ne', hv.ne', hsuv.ne', hTB.ne', hQO1.ne']; ring
  refine (add_le_add (add_le_add hE_le hO0_le) hO1_le).trans ?_
  set M := 100000 * 2800 * 10000000 * 2147483648 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 55 * (2 * u + v) ^ 31 *
      Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * TB
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((19755 / 100000 : ℝ) * (P_B6 u v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 31 * Q_B u v)) -
      ((495 / 2800 : ℝ) * (P_B6 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 31 * Q_B (2 * u) v)) +
       (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 (2 * u + v) v /
         (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * (2 * (u + v)) ^ 31 * Q_B (2 * u + v) v)) +
       (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 v (2 * u + v) /
         (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * (2 * (u + v)) ^ 31 * Q_B v (2 * u + v))))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((19755 / 100000 : ℝ) * (P_B6 u v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 31 * Q_B u v)) -
      ((495 / 2800 : ℝ) * (P_B6 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 31 * Q_B (2 * u) v)) +
       (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 (2 * u + v) v /
         (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * (2 * (u + v)) ^ 31 * Q_B (2 * u + v) v)) +
       (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 v (2 * u + v) /
         (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * (2 * (u + v)) ^ 31 * Q_B v (2 * u + v))))) =
      (u + v) ^ 24 * (
        19755 * 2800 * 2147483648 * (2 * u + v) ^ 31 * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * TB * P_B6 u v
        - 100000 * (495 * 2147483648 * (u + v) ^ 31 * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * TB * P_B6 (2 * u) v
                + 28 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * u ^ 2 * (2 * u + v) ^ 27 * Q_B u v * Q_B (2 * u) v *
                  (Q_B v (2 * u + v) * P_B6 (2 * u + v) v + Q_B (2 * u + v) v * P_B6 v (2 * u + v)))) := by
    dsimp only [M]
    generalize Q_B u v = q0 at hQ0 ⊢
    generalize Q_B (2 * u) v = qe at hQE ⊢
    generalize Q_B (2 * u + v) v = qo0 at hQO0 ⊢
    generalize Q_B v (2 * u + v) = qo1 at hQO1 ⊢
    generalize Real.sqrt (u * v) = suv at hsuv ⊢
    field_simp
    ring
  rw [hclear]
  have hid : (u + v) ^ 24 * (
        19755 * 2800 * 2147483648 * (2 * u + v) ^ 31 * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * TB * P_B6 u v
        - 100000 * (495 * 2147483648 * (u + v) ^ 31 * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * TB * P_B6 (2 * u) v
                + 28 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * u ^ 2 * (2 * u + v) ^ 27 * Q_B u v * Q_B (2 * u) v *
                  (Q_B v (2 * u + v) * P_B6 (2 * u + v) v + Q_B (2 * u + v) v * P_B6 v (2 * u + v)))) =
      594433342228806588432384000 * v ^ 95 + 3873436813814963814531072000 * u * v ^ 94 +
      329651988164031744714240000 * u ^ 2 * v ^ 93 +
      4098095510953478715949049856000 * u ^ 3 * v ^ 92 +
      804780816356841132393725760000 * u ^ 4 * v ^ 91 +
      30782803724309377029517642880000 * u ^ 5 * v ^ 90 +
      10775161992469081756616299994112000 * u ^ 6 * v ^ 89 +
      15036375459776377203564359337728000 * u ^ 7 * v ^ 88 +
      259774539792967614824140932638912000 * u ^ 8 * v ^ 87 +
      21865483280676184663960261668227968000 * u ^ 9 * v ^ 86 +
      206362382304856824892805358225756032000 * u ^ 10 * v ^ 85 +
      737919100782490896309079060223277824000 * u ^ 11 * v ^ 84 +
      8683780133933376052441860653049744704000 * u ^ 12 * v ^ 83 +
      154890648977148332997089745517989551232000 * u ^ 13 * v ^ 82 +
      1350377203863663990782388166335112953600000 * u ^ 14 * v ^ 81 +
      7338489123369441145553460932672553245440000 * u ^ 15 * v ^ 80 +
      42829584270842626745362444715830078974656000 * u ^ 16 * v ^ 79 +
      380069583888459582247783726949642453515136000 * u ^ 17 * v ^ 78 +
      3201685468877511276734601765841486735185024000 * u ^ 18 * v ^ 77 +
      20468171250217100375915202744713353249859328000 * u ^ 19 * v ^ 76 +
      103067708754700673148170856695850449612793280000 * u ^ 20 * v ^ 75 +
      459508662544317659854802907383186343723021696000 * u ^ 21 * v ^ 74 +
      2068879137419131905715203325813589751388220928000 * u ^ 22 * v ^ 73 +
      9763754612502301510425760160833697691341530368000 * u ^ 23 * v ^ 72 +
      44964504598583054333917719964921612772017982528000 * u ^ 24 * v ^ 71 +
      188657732668748609511623261411433579813133848192000 * u ^ 25 * v ^ 70 +
      708879119459537416604136411034715988506152097920000 * u ^ 26 * v ^ 69 +
      2431934509180192065379613290710029107172601467136000 * u ^ 27 * v ^ 68 +
      7876412919896949253831484153405933126713884165056000 * u ^ 28 * v ^ 67 +
      24741291316514686507926708590153718260416814466432000 * u ^ 29 * v ^ 66 +
      75899017447771515930537037926964672810350356051712000 * u ^ 30 * v ^ 65 +
      224983787556306615784855709702253966164605006240000000 * u ^ 31 * v ^ 64 +
      634797343790007914879383833255513575653925843435584000 * u ^ 32 * v ^ 63 +
      1688043211419095121245061142716743349165648150620800000 * u ^ 33 * v ^ 62 +
      4217322929135165240275203424224765359724021326368128000 * u ^ 34 * v ^ 61 +
      9912973789234812659905859230390099399678178130470144000 * u ^ 35 * v ^ 60 +
      22001186650376250687280882828766108534785751910869504000 * u ^ 36 * v ^ 59 +
      46321689316783141371515209797797290842165049494690816000 * u ^ 37 * v ^ 58 +
      93018322799037357740670406905732512336752459462873088000 * u ^ 38 * v ^ 57 +
      179172875435024540259287434694478002627859310873927680000 * u ^ 39 * v ^ 56 +
      332601032244742334573820288102465933852193036075728896000 * u ^ 40 * v ^ 55 +
      596109562260649268965763960269410548553061964146442240000 * u ^ 41 * v ^ 54 +
      1029488635441524614605266716826539247158358890064969728000 * u ^ 42 * v ^ 53 +
      1704595644500727928983850660998202456543548922240958464000 * u ^ 43 * v ^ 52 +
      2690012141797604935958981893388392455112588213231157248000 * u ^ 44 * v ^ 51 +
      4027766061558678694803927662753652734323805399354441728000 * u ^ 45 * v ^ 50 +
      5711992065284912057054591438022791115531683439932604416000 * u ^ 46 * v ^ 49 +
      7679949824739924046835312803115938849170392715719868416000 * u ^ 47 * v ^ 48 +
      9815874906639865534618726651194366562378859883058429952000 * u ^ 48 * v ^ 47 +
      11957397206780432978635005205864996068341084829207494656000 * u ^ 49 * v ^ 46 +
      13898488627559411902115981431760942066765370658668937216000 * u ^ 50 * v ^ 45 +
      15401925688091239245900149931774827525359347917545013248000 * u ^ 51 * v ^ 44 +
      16243305180829955160211347157054191728381664720223993856000 * u ^ 52 * v ^ 43 +
      16284983829975847455282342614273425577824207960505581568000 * u ^ 53 * v ^ 42 +
      15537813866349046778821399959750243554571189201680728064000 * u ^ 54 * v ^ 41 +
      14159028923240467389387181057529495748125982031429500928000 * u ^ 55 * v ^ 40 +
      12379519625005719853475098917656879011816974371692478464000 * u ^ 56 * v ^ 39 +
      10413582040270957302527457574982962051592640439766745088000 * u ^ 57 * v ^ 38 +
      8415101445976323591601530341595233996860924473884278784000 * u ^ 58 * v ^ 37 +
      6493632068731454023377475913477453018781251923240550400000 * u ^ 59 * v ^ 36 +
      4747896261307773727263061017393035151818144377487753216000 * u ^ 60 * v ^ 35 +
      3270680054956758089848584879589286528771940012718555136000 * u ^ 61 * v ^ 34 +
      2122286990186908661530611313939005730981160296569110528000 * u ^ 62 * v ^ 33 +
      1305644531505320535564613371681637626052282452082163712000 * u ^ 63 * v ^ 32 +
      770087001257899420547392971985735604813578966545727488000 * u ^ 64 * v ^ 31 +
      439746011604180067880389744269610036480098489430179840000 * u ^ 65 * v ^ 30 +
      243448506567097838521349456410150781837232842175676416000 * u ^ 66 * v ^ 29 +
      129461442025020063736672106548106860738086826078633984000 * u ^ 67 * v ^ 28 +
      65165368700788338132777840451301553884160749996081152000 * u ^ 68 * v ^ 27 +
      30675301172559137194848216400091224796086207449661440000 * u ^ 69 * v ^ 26 +
      13451000523117407237548873150506120909435878749765632000 * u ^ 70 * v ^ 25 +
      5522958489499683117660891279831156718534780369502208000 * u ^ 71 * v ^ 24 +
      2145551299258028924126356293470734841239438528348160000 * u ^ 72 * v ^ 23 +
      794596397246444266350457197125587722026689811709952000 * u ^ 73 * v ^ 22 +
      279872010534704788280484828830982506454412091719680000 * u ^ 74 * v ^ 21 +
      92606507569772138821951546526208193019275248664576000 * u ^ 75 * v ^ 20 +
      28368858212572804723720176608187049324564302528512000 * u ^ 76 * v ^ 19 +
      7979378821067892029528428408109223327501834518528000 * u ^ 77 * v ^ 18 +
      2065613249777556532967337933507877369153962639360000 * u ^ 78 * v ^ 17 +
      497253055348560934397421756194251797520030105600000 * u ^ 79 * v ^ 16 +
      112241104202539644743180031526878991473577033728000 * u ^ 80 * v ^ 15 +
      23625032685069480487673166149788472800385695744000 * u ^ 81 * v ^ 14 +
      4542160724156321368365353090203702743451828224000 * u ^ 82 * v ^ 13 +
      780110892117615546816046877351256116978253824000 * u ^ 83 * v ^ 12 +
      119143784378715075370837873991270866482102272000 * u ^ 84 * v ^ 11 +
      16539098854940417857498449238983419816312832000 * u ^ 85 * v ^ 10 +
      2132446929983092093552987312420546714533888000 * u ^ 86 * v ^ 9 +
      247160818055449958808345291503079411154944000 * u ^ 87 * v ^ 8 +
      23716672623505149653359651804036179427328000 * u ^ 88 * v ^ 7 +
      1802591122593710812819033411026960777216000 * u ^ 89 * v ^ 6 +
      116906024174193234526417014912561709056000 * u ^ 90 * v ^ 5 +
      6850659775262187173734704537634078720000 * u ^ 91 * v ^ 4 +
      294847660454262061276088159461965824000 * u ^ 92 * v ^ 3 +
      8382074606694355167062526923898880000 * u ^ 93 * v ^ 2 +
      179599354580746695835037259005952000 * u ^ 94 * v +
      816265099535052098060358254592000 * u ^ 95 := by
    dsimp only [TB]; unfold P_B6 Q_B; ring
  rw [hid]; positivity

theorem psiB6_11_le : psiB6 1 1 ≤ 53909031719970117 / 30870077440000000 := by
  unfold psiB6 P_B6 Q_B; norm_num

def P_B7 (u v : ℝ) : ℝ :=
  10010 * v ^ 8 + 370608 * u * v ^ 7 + 2619064 * u ^ 2 * v ^ 6 + 8109192 * u ^ 3 * v ^ 5 +
  13792870 * u ^ 4 * v ^ 4 + 12844272 * u ^ 5 * v ^ 3 + 6565580 * u ^ 6 * v ^ 2 +
  1531992 * u ^ 7 * v + 96585 * u ^ 8

def psiB7 (u v : ℝ) : ℝ :=
  P_B7 u v / (10000 * u ^ 3 * v ^ 3 * (u + v) ^ 7 * Q_B u v)

def rhoB7 : ℝ := 13797 / 100000

theorem psiB7_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB7 u v := by
  unfold psiB7 P_B7 Q_B; positivity

theorem psiB7_lower {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    1 / (u ^ 3 * v ^ 3 * (u + v)) ≤ psiB7 u v := by
  unfold psiB7
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hden : 0 < 10000 * u ^ 3 * v ^ 3 * (u + v) ^ 7 * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hid : P_B7 u v * (u ^ 3 * v ^ 3 * (u + v)) - 1 * (10000 * u ^ 3 * v ^ 3 * (u + v) ^ 7 * Q_B u v) =
      (u ^ 3 * v ^ 3 * (u + v)) * (
      10 * v ^ 8 + 110608 * u * v ^ 7 + 1249064 * u ^ 2 * v ^ 6 + 4789192 * u ^ 3 * v ^ 5 +
      9342870 * u ^ 4 * v ^ 4 + 9384272 * u ^ 5 * v ^ 3 + 5055580 * u ^ 6 * v ^ 2 +
      1211992 * u ^ 7 * v + 76585 * u ^ 8) := by
    unfold P_B7 Q_B; ring
  have hnn : 0 ≤ P_B7 u v * (u ^ 3 * v ^ 3 * (u + v)) - 1 * (10000 * u ^ 3 * v ^ 3 * (u + v) ^ 7 * Q_B u v) := by
    rw [hid]; positivity
  linarith

theorem psiB7_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB7 (2 * u) v + psiB7 (2 * u + v) v + psiB7 v (2 * u + v) ≤ rhoB7 * psiB7 u v := by
  unfold psiB7 rhoB7
  have hQ0 : 0 < Q_B u v := by unfold Q_B; positivity
  have hQE : 0 < Q_B (2 * u) v := by unfold Q_B; positivity
  have hQO0 : 0 < Q_B (2 * u + v) v := by unfold Q_B; positivity
  have hQO1 : 0 < Q_B v (2 * u + v) := by unfold Q_B; positivity
  have h2uv1 : 2 * u + v + v = 2 * (u + v) := by ring
  have h2uv2 : v + (2 * u + v) = 2 * (u + v) := by ring
  rw [h2uv1, h2uv2]
  set M := 100000 * 10000 * 128 * u ^ 3 * v ^ 3 * (u + v) ^ 10 * (2 * u + v) ^ 7 *
      Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((13797 / 100000 : ℝ) * (P_B7 u v / (10000 * u ^ 3 * v ^ 3 * (u + v) ^ 7 * Q_B u v)) -
      (P_B7 (2 * u) v / (10000 * (2 * u) ^ 3 * v ^ 3 * (2 * u + v) ^ 7 * Q_B (2 * u) v) +
       P_B7 (2 * u + v) v / (10000 * (2 * u + v) ^ 3 * v ^ 3 * (2 * (u + v)) ^ 7 * Q_B (2 * u + v) v) +
       P_B7 v (2 * u + v) / (10000 * v ^ 3 * (2 * u + v) ^ 3 * (2 * (u + v)) ^ 7 * Q_B v (2 * u + v)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((13797 / 100000 : ℝ) * (P_B7 u v / (10000 * u ^ 3 * v ^ 3 * (u + v) ^ 7 * Q_B u v)) -
      (P_B7 (2 * u) v / (10000 * (2 * u) ^ 3 * v ^ 3 * (2 * u + v) ^ 7 * Q_B (2 * u) v) +
       P_B7 (2 * u + v) v / (10000 * (2 * u + v) ^ 3 * v ^ 3 * (2 * (u + v)) ^ 7 * Q_B (2 * u + v) v) +
       P_B7 v (2 * u + v) / (10000 * v ^ 3 * (2 * u + v) ^ 3 * (2 * (u + v)) ^ 7 * Q_B v (2 * u + v)))) =
      (u + v) ^ 3 * (
        13797 * 128 * (2 * u + v) ^ 7 * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * P_B7 u v
        - 100000 * (16 * (u + v) ^ 7 * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * P_B7 (2 * u) v
                + u ^ 3 * (2 * u + v) ^ 4 * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v) * P_B7 (2 * u + v) v
                + u ^ 3 * (2 * u + v) ^ 4 * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v * P_B7 v (2 * u + v))) := by
    dsimp only [M]
    generalize Q_B u v = q0 at hQ0 ⊢
    generalize Q_B (2 * u) v = qe at hQE ⊢
    generalize Q_B (2 * u + v) v = qo0 at hQO0 ⊢
    generalize Q_B v (2 * u + v) = qo1 at hQO1 ⊢
    field_simp
    ring
  rw [hclear]
  have hid : (u + v) ^ 3 * (
        13797 * 128 * (2 * u + v) ^ 7 * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * P_B7 u v
        - 100000 * (16 * (u + v) ^ 7 * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * P_B7 (2 * u) v
                + u ^ 3 * (2 * u + v) ^ 4 * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v) * P_B7 (2 * u + v) v
                + u ^ 3 * (2 * u + v) ^ 4 * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v * P_B7 v (2 * u + v))) =
      879102864640 * v ^ 24 + 1246899281152 * u * v ^ 23 + 36278750769408 * u ^ 2 * v ^ 22 +
      68211132556608 * u ^ 3 * v ^ 21 + 759716228571968 * u ^ 4 * v ^ 20 +
      14512345909430080 * u ^ 5 * v ^ 19 + 79815430945383872 * u ^ 6 * v ^ 18 +
      220179835764312448 * u ^ 7 * v ^ 17 + 452657940431807872 * u ^ 8 * v ^ 16 +
      1208682186124477568 * u ^ 9 * v ^ 15 + 3686576732973494144 * u ^ 10 * v ^ 14 +
      8492010769874951552 * u ^ 11 * v ^ 13 + 13308098518160123136 * u ^ 12 * v ^ 12 +
      14095837730828530688 * u ^ 13 * v ^ 11 + 10216237456938190848 * u ^ 14 * v ^ 10 +
      5669395040662700032 * u ^ 15 * v ^ 9 + 3498887098288586752 * u ^ 16 * v ^ 8 +
      2625225176447107072 * u ^ 17 * v ^ 7 + 1488426016270254080 * u ^ 18 * v ^ 6 +
      468742017278312448 * u ^ 19 * v ^ 5 + 68185263900131328 * u ^ 20 * v ^ 4 +
      5536639890227200 * u ^ 21 * v ^ 3 + 539733782429696 * u ^ 22 * v ^ 2 +
      30476259557376 * u ^ 23 * v + 611298836480 * u ^ 24 := by
    unfold P_B7 Q_B; ring
  rw [hid]; positivity

theorem psiB7_11_le : psiB7 1 1 ≤ 45940173 / 29440000 := by
  unfold psiB7 P_B7 Q_B; norm_num

def P_B9 (u v : ℝ) : ℝ :=
  10010 * v ^ 8 + 344224 * u * v ^ 7 + 2352840 * u ^ 2 * v ^ 6 + 7179872 * u ^ 3 * v ^ 5 +
  12687150 * u ^ 4 * v ^ 4 + 12791352 * u ^ 5 * v ^ 3 + 7196448 * u ^ 6 * v ^ 2 +
  1866472 * u ^ 7 * v + 124257 * u ^ 8

def psiB9 (u v : ℝ) : ℝ :=
  P_B9 u v / (10000 * u ^ 4 * v ^ 4 * (u + v) ^ 7 * Q_B u v)

def rhoB9 : ℝ := 1351 / 20000

theorem psiB9_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB9 u v := by
  unfold psiB9 P_B9 Q_B; positivity

theorem psiB9_lower {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    1 / (u ^ 4 * v ^ 4 * (u + v)) ≤ psiB9 u v := by
  unfold psiB9
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hden : 0 < 10000 * u ^ 4 * v ^ 4 * (u + v) ^ 7 * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hid : P_B9 u v * (u ^ 4 * v ^ 4 * (u + v)) - 1 * (10000 * u ^ 4 * v ^ 4 * (u + v) ^ 7 * Q_B u v) =
      (u ^ 4 * v ^ 4 * (u + v)) * (
      10 * v ^ 8 + 84224 * u * v ^ 7 + 982840 * u ^ 2 * v ^ 6 + 3859872 * u ^ 3 * v ^ 5 +
      8237150 * u ^ 4 * v ^ 4 + 9331352 * u ^ 5 * v ^ 3 + 5686448 * u ^ 6 * v ^ 2 +
      1546472 * u ^ 7 * v + 104257 * u ^ 8) := by
    unfold P_B9 Q_B; ring
  have hnn : 0 ≤ P_B9 u v * (u ^ 4 * v ^ 4 * (u + v)) - 1 * (10000 * u ^ 4 * v ^ 4 * (u + v) ^ 7 * Q_B u v) := by
    rw [hid]; positivity
  linarith

theorem psiB9_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB9 (2 * u) v + psiB9 (2 * u + v) v + psiB9 v (2 * u + v) ≤ rhoB9 * psiB9 u v := by
  unfold psiB9 rhoB9
  have hQ0 : 0 < Q_B u v := by unfold Q_B; positivity
  have hQE : 0 < Q_B (2 * u) v := by unfold Q_B; positivity
  have hQO0 : 0 < Q_B (2 * u + v) v := by unfold Q_B; positivity
  have hQO1 : 0 < Q_B v (2 * u + v) := by unfold Q_B; positivity
  have h2uv1 : 2 * u + v + v = 2 * (u + v) := by ring
  have h2uv2 : v + (2 * u + v) = 2 * (u + v) := by ring
  rw [h2uv1, h2uv2]
  set M := 20000 * 10000 * 128 * u ^ 4 * v ^ 4 * (u + v) ^ 10 * (2 * u + v) ^ 7 *
      Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((1351 / 20000 : ℝ) * (P_B9 u v / (10000 * u ^ 4 * v ^ 4 * (u + v) ^ 7 * Q_B u v)) -
      (P_B9 (2 * u) v / (10000 * (2 * u) ^ 4 * v ^ 4 * (2 * u + v) ^ 7 * Q_B (2 * u) v) +
       P_B9 (2 * u + v) v / (10000 * (2 * u + v) ^ 4 * v ^ 4 * (2 * (u + v)) ^ 7 * Q_B (2 * u + v) v) +
       P_B9 v (2 * u + v) / (10000 * v ^ 4 * (2 * u + v) ^ 4 * (2 * (u + v)) ^ 7 * Q_B v (2 * u + v)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((1351 / 20000 : ℝ) * (P_B9 u v / (10000 * u ^ 4 * v ^ 4 * (u + v) ^ 7 * Q_B u v)) -
      (P_B9 (2 * u) v / (10000 * (2 * u) ^ 4 * v ^ 4 * (2 * u + v) ^ 7 * Q_B (2 * u) v) +
       P_B9 (2 * u + v) v / (10000 * (2 * u + v) ^ 4 * v ^ 4 * (2 * (u + v)) ^ 7 * Q_B (2 * u + v) v) +
       P_B9 v (2 * u + v) / (10000 * v ^ 4 * (2 * u + v) ^ 4 * (2 * (u + v)) ^ 7 * Q_B v (2 * u + v)))) =
      (u + v) ^ 3 * (
        1351 * 128 * (2 * u + v) ^ 7 * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * P_B9 u v
        - 20000 * (8 * (u + v) ^ 7 * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * P_B9 (2 * u) v
                + u ^ 4 * (2 * u + v) ^ 3 * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v) * P_B9 (2 * u + v) v
                + u ^ 4 * (2 * u + v) ^ 3 * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v * P_B9 v (2 * u + v))) := by
    dsimp only [M]
    generalize Q_B u v = q0 at hQ0 ⊢
    generalize Q_B (2 * u) v = qe at hQE ⊢
    generalize Q_B (2 * u + v) v = qo0 at hQO0 ⊢
    generalize Q_B v (2 * u + v) = qo1 at hQO1 ⊢
    field_simp
    ring
  rw [hclear]
  have hid : (u + v) ^ 3 * (
        1351 * 128 * (2 * u + v) ^ 7 * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * P_B9 u v
        - 20000 * (8 * (u + v) ^ 7 * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * P_B9 (2 * u) v
                + u ^ 4 * (2 * u + v) ^ 3 * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v) * P_B9 (2 * u + v) v
                + u ^ 4 * (2 * u + v) ^ 3 * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v * P_B9 v (2 * u + v))) =
      68457509120 * v ^ 24 + 270559140608 * u * v ^ 23 + 4593259282688 * u ^ 2 * v ^ 22 +
      12419457265920 * u ^ 3 * v ^ 21 + 136219052860736 * u ^ 4 * v ^ 20 +
      1822183402219200 * u ^ 5 * v ^ 19 + 9788672732491200 * u ^ 6 * v ^ 18 +
      31047927951859264 * u ^ 7 * v ^ 17 + 81899127481602944 * u ^ 8 * v ^ 16 +
      219919396006105216 * u ^ 9 * v ^ 15 + 535799485242405248 * u ^ 10 * v ^ 14 +
      1019671457416290688 * u ^ 11 * v ^ 13 + 1460904973937873152 * u ^ 12 * v ^ 12 +
      1616341006392309760 * u ^ 13 * v ^ 11 + 1458252063706726400 * u ^ 14 * v ^ 10 +
      1141196327113908224 * u ^ 15 * v ^ 9 + 790522955397382144 * u ^ 16 * v ^ 8 +
      454753039941664768 * u ^ 17 * v ^ 7 + 192394706713935872 * u ^ 18 * v ^ 6 +
      52786993862770688 * u ^ 19 * v ^ 5 + 9021436659695616 * u ^ 20 * v ^ 4 +
      1335699947388928 * u ^ 21 * v ^ 3 + 172306126077952 * u ^ 22 * v ^ 2 +
      10043822964736 * u ^ 23 * v + 157106044928 * u ^ 24 := by
    unfold P_B9 Q_B; ring
  rw [hid]; positivity

theorem psiB9_11_le : psiB9 1 1 ≤ 356421 / 235520 := by
  unfold psiB9 P_B9 Q_B; norm_num

/-! ### 5. Inverse-product, coupling, and unified `FwdSpec`/`BackSpec` interfaces -/

theorem inv_prod_le_phiF4 {C D M Mh : ℝ} (hC : 0 < C) (hD : 0 < D) (hM : 0 < M) (hMh : 0 < Mh)
    (hCD : C * D ≤ M) (hsq : M ^ 2 ≤ Mh ^ 2) :
    1 / (C * D) ≤ (Mh / 2) * phiF4 C D := by
  have hMle : M ≤ Mh := le_of_sq_le_sq hsq hMh.le
  have hfl := phiF4_lower hC hD
  have h4 : 2 * Real.sqrt (C * D) ≤ C + D := by
    have hsq' : (2 * Real.sqrt (C * D)) ^ 2 ≤ (C + D) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (C - D)]
    exact le_of_sq_le_sq hsq' (by positivity)
  have h2 : 2 / (C * D) ^ 2 ≤ (C + D) / (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) := by
    have hs : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hlhs : 2 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) = (2 * Real.sqrt (C * D)) * (C * D) ^ 2 := by ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have h1 : 1 / (C * D) ≤ (Mh / 2) * (2 / (C * D) ^ 2) := by
    have hrhs : (Mh / 2) * (2 / (C * D) ^ 2) = Mh / (C * D) ^ 2 := by ring
    rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hCD.trans hMle, mul_pos hC hD]
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (mul_le_mul_of_nonneg_left hfl (by positivity)))

theorem inv_prod_le_odd_aux {C D M Mh Phi : ℝ} (k : Nat)
    (hC : 0 < C) (hD : 0 < D) (hM : 0 < M) (hMh : 0 < Mh)
    (hCD : C * D ≤ M) (hsq : M ^ (2 * k - 3) ≤ Mh ^ 2)
    (hk : 2 ≤ k) (hfl : (C + D) / (C ^ k * D ^ k) ≤ Phi) :
    1 / (C * D) ≤ (Mh / 2) * Phi := by
  have hpow : (C * D) ^ (2 * k - 3) ≤ Mh ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hCD (2 * k - 3)).trans hsq
  have h4 : 4 * (C * D) ≤ (C + D) ^ 2 := by nlinarith [sq_nonneg (C - D)]
  have hnum : 4 * (C * D) ^ (2 * k - 2) ≤ Mh ^ 2 * (C + D) ^ 2 := by
    have h1 := mul_le_mul hpow h4 (by positivity) (by positivity)
    have he : (C * D) ^ (2 * k - 3) * (C * D) = (C * D) ^ (2 * k - 2) := by
      rw [← pow_succ, show 2 * k - 3 + 1 = 2 * k - 2 by omega]
    linarith [show 4 * (C * D) ^ (2 * k - 2) = (C * D) ^ (2 * k - 3) * (4 * (C * D)) by rw [← he]; ring]
  have h2k : 4 * (C * D) ^ (2 * k) ≤ Mh ^ 2 * (C + D) ^ 2 * (C * D) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hnum (sq_nonneg (C * D))
    have he : (C * D) ^ (2 * k - 2) * (C * D) ^ 2 = (C * D) ^ (2 * k) := by
      rw [← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
    linarith [show 4 * (C * D) ^ (2 * k - 2) * (C * D) ^ 2 = 4 * (C * D) ^ (2 * k) by rw [mul_assoc, he]]
  have hsq_le : (1 / (C * D)) ^ 2 ≤ ((Mh / 2) * ((C + D) / (C ^ k * D ^ k))) ^ 2 := by
    have hrhs : ((Mh / 2) * ((C + D) / (C ^ k * D ^ k))) ^ 2 =
        Mh ^ 2 * (C + D) ^ 2 / (4 * (C * D) ^ (2 * k)) := by
      have hp : (C ^ k * D ^ k) ^ 2 = (C * D) ^ (2 * k) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, mul_comm k 2]
      field_simp [hC.ne', hD.ne']; rw [← hp]; ring
    rw [hrhs, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h1 : 1 / (C * D) ≤ (Mh / 2) * ((C + D) / (C ^ k * D ^ k)) := le_of_sq_le_sq hsq_le (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_left hfl (by positivity))

theorem coupling_lower_4 {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (14101 / 1000 : ℝ) ≤ phiF4 C D * ((u * v) * psiB6 u v) * (C * u + D * v) ^ 4 := by
  have hf := phiF4_lower hC hD
  have hb : 1 / (u * v * Real.sqrt (u * v) * (u + v)) ≤ (u * v) * psiB6 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB6_lower hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    have hs : Real.sqrt (u * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hu.ne', hv.ne', hs, (show (0 : ℝ) < u + v by positivity).ne']
  have hfb := mul_le_mul hf hb (by positivity) (phiF4_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : 0 ≤ (C * u + D * v) ^ 4))
  have hpoly8 (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : 16777216 * X ^ 3 * Y ^ 5 ≤ 84375 * (X + Y) ^ 8 := by
    have h : 84375 * (X + Y) ^ 8 - 16777216 * X ^ 3 * Y ^ 5 =
        (5 * X - 3 * Y) ^ 2 * (
          9375 * Y ^ 6 + 106250 * X * Y ^ 5 + 590625 * X ^ 2 * Y ^ 4 + 334476 * X ^ 3 * Y ^ 3 +
          130545 * X ^ 4 * Y ^ 2 + 31050 * X ^ 5 * Y + 3375 * X ^ 6) := by ring
    have hnn : 0 ≤ 84375 * (X + Y) ^ 8 - 16777216 * X ^ 3 * Y ^ 5 := by rw [h]; positivity
    linarith
  have hpoly4 (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
      (14101 / 1000 : ℝ) * X * Y ^ 2 * Real.sqrt (X * Y) ≤ (X + Y) ^ 4 := by
    have hsq : ((14101 / 1000 : ℝ) * X * Y ^ 2 * Real.sqrt (X * Y)) ^ 2 ≤ ((X + Y) ^ 4) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
      have h8 := hpoly8 X Y hX hY
      have hc : (14101 / 1000 : ℝ) ^ 2 * 84375 ≤ 16777216 := by norm_num
      have hxy : 0 ≤ X ^ 3 * Y ^ 5 := by positivity
      have h1 : (14101 / 1000 : ℝ) ^ 2 * (84375 * (X ^ 3 * Y ^ 5)) ≤ 16777216 * X ^ 3 * Y ^ 5 := by nlinarith
      have hl : (14101 / 1000 : ℝ) ^ 2 * X ^ 2 * (Y ^ 2) ^ 2 * (X * Y) = (14101 / 1000 : ℝ) ^ 2 * (X ^ 3 * Y ^ 5) := by ring
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (hpoly4 (C * u) (D * v) (by positivity) (by positivity)) hC.le
  have h2 := mul_le_mul_of_nonneg_left (hpoly4 (D * v) (C * u) (by positivity) (by positivity)) hD.le
  have hsqrt_eq : Real.sqrt (C * u * (D * v)) = Real.sqrt (C * D) * Real.sqrt (u * v) := by
    rw [show C * u * (D * v) = (C * D) * (u * v) by ring, Real.sqrt_mul (by positivity)]
  have hsqrt_eq2 : Real.sqrt (D * v * (C * u)) = Real.sqrt (C * D) * Real.sqrt (u * v) := by
    rw [mul_comm (D * v) (C * u), hsqrt_eq]
  rw [hsqrt_eq] at h1; rw [hsqrt_eq2] at h2
  have hcomb : (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (u * v * Real.sqrt (u * v) * (u + v))) ≤
      (C + D) * (C * u + D * v) ^ 4 := by
    have hsum : C * ((14101 / 1000 : ℝ) * (C * u) * (D * v) ^ 2 * (Real.sqrt (C * D) * Real.sqrt (u * v))) +
        D * ((14101 / 1000 : ℝ) * (D * v) * (C * u) ^ 2 * (Real.sqrt (C * D) * Real.sqrt (u * v))) =
        (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (u * v * Real.sqrt (u * v) * (u + v))) := by ring
    have hrhs : C * (C * u + D * v) ^ 4 + D * (D * v + C * u) ^ 4 = (C + D) * (C * u + D * v) ^ 4 := by ring
    linarith
  have hden : 0 < C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (u * v * Real.sqrt (u * v) * (u + v)) := by positivity
  have hlhs : (C + D) / (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) * (1 / (u * v * Real.sqrt (u * v) * (u + v))) * (C * u + D * v) ^ 4 =
      (C + D) * (C * u + D * v) ^ 4 / (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (u * v * Real.sqrt (u * v) * (u + v))) := by
    field_simp [hC.ne', hD.ne', hu.ne', hv.ne', (Real.sqrt_pos.mpr (by positivity : 0 < C * D)).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < u * v)).ne', (show (0 : ℝ) < u + v by positivity).ne']
  rw [hlhs, le_div_iff₀ hden]; exact hcomb

theorem phiF4_lower2 {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (27 * C + 10 * D) / (10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D))) ≤ phiF4 C D := by
  unfold phiF4
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hs : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 45 * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_F4 C D - 1000000 * (27 * C + 10 * D) * (C + D) ^ 45 * Q_F C D := by
    have hid : (C + D) ^ 5 * (P_F4 C D - 1000000 * (27 * C + 10 * D) * (C + D) ^ 45 * Q_F C D) =
      20 * D ^ 53 + 646591201 * C * D ^ 52 +
      10843904267 * C ^ 2 * D ^ 51 + 550428398919 * C ^ 3 * D ^ 50 +
      3378678747420 * C ^ 4 * D ^ 49 + 86611885528665 * C ^ 5 * D ^ 48 +
      606534259831261 * C ^ 6 * D ^ 47 + 3324964649856650 * C ^ 7 * D ^ 46 +
      38806434430414532 * C ^ 8 * D ^ 45 + 148119621051873532 * C ^ 9 * D ^ 44 +
      579732307389875758 * C ^ 10 * D ^ 43 + 3896936373724222873 * C ^ 11 * D ^ 42 +
      12845346781686403310 * C ^ 12 * D ^ 41 + 28924096953504433648 * C ^ 13 * D ^ 40 +
      125152956285578677464 * C ^ 14 * D ^ 39 + 406420213583310191680 * C ^ 15 * D ^ 38 +
      678843751432241038976 * C ^ 16 * D ^ 37 + 1486133203277287074240 * C ^ 17 * D ^ 36 +
      4594097060132177766400 * C ^ 18 * D ^ 35 + 8080462213830472389760 * C ^ 19 * D ^ 34 +
      9783240172438174963584 * C ^ 20 * D ^ 33 + 18855306993994942313152 * C ^ 21 * D ^ 32 +
      37307354785616035401728 * C ^ 22 * D ^ 31 + 44385106461973000985600 * C ^ 23 * D ^ 30 +
      41437864050085632753152 * C ^ 24 * D ^ 29 + 59799666095691729591552 * C ^ 25 * D ^ 28 +
      84894447138137053548544 * C ^ 26 * D ^ 27 + 73219348941991844487680 * C ^ 27 * D ^ 26 +
      49399802911037823457792 * C ^ 28 * D ^ 25 + 54029569465761553683712 * C ^ 29 * D ^ 24 +
      57240452542605300428800 * C ^ 30 * D ^ 23 + 35203244960932225768448 * C ^ 31 * D ^ 22 +
      16898666254685536596608 * C ^ 32 * D ^ 21 + 14186999981896518486208 * C ^ 33 * D ^ 20 +
      11058810100837535752192 * C ^ 34 * D ^ 19 + 4667560548885251947648 * C ^ 35 * D ^ 18 +
      1501200045898617924480 * C ^ 36 * D ^ 17 + 1046945972620485710784 * C ^ 37 * D ^ 16 +
      582250215509609132736 * C ^ 38 * D ^ 15 + 129819066202172992856 * C ^ 39 * D ^ 14 +
      31316967470227276472 * C ^ 40 * D ^ 13 + 22491135999409476479 * C ^ 41 * D ^ 12 +
      5322082468745175685 * C ^ 42 * D ^ 11 + 431747994565089057 * C ^ 43 * D ^ 10 +
      257050576774043207 * C ^ 44 * D ^ 9 + 64515547538825035 * C ^ 45 * D ^ 8 +
      2271123444893486 * C ^ 46 * D ^ 7 + 928690545084071 * C ^ 47 * D ^ 6 +
      161350085477191 * C ^ 48 * D ^ 5 + 241075253235 * C ^ 49 * D ^ 4 +
      1059588150551 * C ^ 50 * D ^ 3 + 8649490094 * C ^ 51 * D ^ 2 +
      998635712 * C ^ 52 * D + 524549 * C ^ 53 := by
      unfold P_F4 Q_F; ring
    have h3 : 0 ≤ (C + D) ^ 5 * (P_F4 C D - 1000000 * (27 * C + 10 * D) * (C + D) ^ 45 * Q_F C D) := by
      rw [hid]; positivity
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h3
  have hm : 0 ≤ C ^ 2 * D ^ 2 * Real.sqrt (C * D) := by positivity
  nlinarith [mul_nonneg hpol hm]

theorem psiB6_lower2 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (4 * u + v) / (u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 2) ≤ psiB6 u v := by
  unfold psiB6
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hs : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 31 * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_B6 u v - 10000000 * (4 * u + v) * (u + v) ^ 29 * Q_B u v := by
    have hid : (u + v) * (P_B6 u v - 10000000 * (4 * u + v) * (u + v) ^ 29 * Q_B u v) =
      2 * v ^ 33 + 229662954 * u * v ^ 32 + 4355024219 * u ^ 2 * v ^ 31 +
      93624476310 * u ^ 3 * v ^ 30 + 590980137437 * u ^ 4 * v ^ 29 +
      7127033940618 * u ^ 5 * v ^ 28 + 18539495942926 * u ^ 6 * v ^ 27 +
      203182263192128 * u ^ 7 * v ^ 26 + 180555300018866 * u ^ 8 * v ^ 25 +
      2674626168321504 * u ^ 9 * v ^ 24 + 669832493348404 * u ^ 10 * v ^ 23 +
      16487864454327460 * u ^ 11 * v ^ 22 + 4846547388578376 * u ^ 12 * v ^ 21 +
      45971860261347048 * u ^ 13 * v ^ 20 + 32296969106666596 * u ^ 14 * v ^ 19 +
      61638288002815652 * u ^ 15 * v ^ 18 + 77119154183099216 * u ^ 16 * v ^ 17 +
      54259348714280272 * u ^ 17 * v ^ 16 + 76811785429505728 * u ^ 18 * v ^ 15 +
      39601215717546480 * u ^ 19 * v ^ 14 + 39203037600322120 * u ^ 20 * v ^ 13 +
      18729121736147096 * u ^ 21 * v ^ 12 + 11741788776985620 * u ^ 22 * v ^ 11 +
      4859906000118177 * u ^ 23 * v ^ 10 + 2053323958109007 * u ^ 24 * v ^ 9 +
      664703503799223 * u ^ 25 * v ^ 8 + 192292042812578 * u ^ 26 * v ^ 7 +
      44385009628474 * u ^ 27 * v ^ 6 + 8404152772405 * u ^ 28 * v ^ 5 +
      1226341047865 * u ^ 29 * v ^ 4 + 133047987302 * u ^ 30 * v ^ 3 +
      9653751269 * u ^ 31 * v ^ 2 + 408211070 * u ^ 32 * v + 5119342 * u ^ 33 := by
      unfold P_B6 Q_B; ring
    have h3 : 0 ≤ (u + v) * (P_B6 u v - 10000000 * (4 * u + v) * (u + v) ^ 29 * Q_B u v) := by
      rw [hid]; positivity
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h3
  have hm : 0 ≤ u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 2 := by positivity
  nlinarith [mul_nonneg hpol hm]

theorem coupling_lower_4b {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (380727 / 10000 : ℝ) ≤ phiF4 C D * ((u * v) * psiB6 u v) * (C * u + D * v) ^ 4 := by
  have hf := phiF4_lower2 hC hD
  have hsuv : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hsCD : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hb : (4 * u + v) / (u * v * Real.sqrt (u * v) * (u + v) ^ 2) ≤ (u * v) * psiB6 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB6_lower2 hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    field_simp [hu.ne', hv.ne', hsuv.ne', (show (0 : ℝ) < u + v by positivity).ne']
  have hfb := mul_le_mul hf hb (by positivity) (phiF4_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : 0 ≤ (C * u + D * v) ^ 4))
  have hpoly8 (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : 16777216 * X ^ 3 * Y ^ 5 ≤ 84375 * (X + Y) ^ 8 := by
    have h : 84375 * (X + Y) ^ 8 - 16777216 * X ^ 3 * Y ^ 5 =
        (5 * X - 3 * Y) ^ 2 * (
          9375 * Y ^ 6 + 106250 * X * Y ^ 5 + 590625 * X ^ 2 * Y ^ 4 + 334476 * X ^ 3 * Y ^ 3 +
          130545 * X ^ 4 * Y ^ 2 + 31050 * X ^ 5 * Y + 3375 * X ^ 6) := by ring
    have hnn : 0 ≤ 84375 * (X + Y) ^ 8 - 16777216 * X ^ 3 * Y ^ 5 := by rw [h]; positivity
    linarith
  have hpoly4 (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
      (14101 / 1000 : ℝ) * X * Y ^ 2 * Real.sqrt (X * Y) ≤ (X + Y) ^ 4 := by
    have hsq : ((14101 / 1000 : ℝ) * X * Y ^ 2 * Real.sqrt (X * Y)) ^ 2 ≤ ((X + Y) ^ 4) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
      have h8 := hpoly8 X Y hX hY
      have hc : (14101 / 1000 : ℝ) ^ 2 * 84375 ≤ 16777216 := by norm_num
      have hxy : 0 ≤ X ^ 3 * Y ^ 5 := by positivity
      have h1 : (14101 / 1000 : ℝ) ^ 2 * (84375 * (X ^ 3 * Y ^ 5)) ≤ 16777216 * X ^ 3 * Y ^ 5 := by nlinarith
      have hl : (14101 / 1000 : ℝ) ^ 2 * X ^ 2 * (Y ^ 2) ^ 2 * (X * Y) = (14101 / 1000 : ℝ) ^ 2 * (X ^ 3 * Y ^ 5) := by ring
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (hpoly4 (C * u) (D * v) (by positivity) (by positivity)) hC.le
  have h2 := mul_le_mul_of_nonneg_left (hpoly4 (D * v) (C * u) (by positivity) (by positivity)) hD.le
  have hsqrt_eq : Real.sqrt (C * u * (D * v)) = Real.sqrt (C * D) * Real.sqrt (u * v) := by
    rw [show C * u * (D * v) = (C * D) * (u * v) by ring, Real.sqrt_mul (by positivity)]
  have hsqrt_eq2 : Real.sqrt (D * v * (C * u)) = Real.sqrt (C * D) * Real.sqrt (u * v) := by
    rw [mul_comm (D * v) (C * u), hsqrt_eq]
  rw [hsqrt_eq] at h1; rw [hsqrt_eq2] at h2
  set S : ℝ := Real.sqrt (C * D) * Real.sqrt (u * v) with hS
  have hSpos : 0 < S := by positivity
  -- weighted sum: 27 * h1 + 10 * h2
  have hw : (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * (27 * v + 10 * u) ≤
      (27 * C + 10 * D) * (C * u + D * v) ^ 4 := by
    have e1 : C * ((14101 / 1000 : ℝ) * (C * u) * (D * v) ^ 2 * S) = (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * v := by ring
    have e2 : D * ((14101 / 1000 : ℝ) * (D * v) * (C * u) ^ 2 * S) = (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * u := by ring
    have e3 : D * (D * v + C * u) ^ 4 = D * (C * u + D * v) ^ 4 := by ring
    rw [e1] at h1; rw [e2, e3] at h2
    nlinarith
  have hquad : 27 * (u + v) ^ 2 ≤ (27 * v + 10 * u) * (4 * u + v) := by nlinarith [mul_pos hu hv, sq_nonneg u]
  have hA : 0 ≤ (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) := by positivity
  have hchain : (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * (27 * (u + v) ^ 2) ≤
      (27 * C + 10 * D) * (4 * u + v) * (C * u + D * v) ^ 4 := by
    have := mul_le_mul_of_nonneg_left hquad hA
    have h4 : 0 ≤ 4 * u + v := by positivity
    have := mul_le_mul_of_nonneg_right hw h4
    nlinarith
  have hden : 0 < 10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) * (u * v * Real.sqrt (u * v) * (u + v) ^ 2) := by positivity
  have hlhs : (27 * C + 10 * D) / (10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D))) *
      ((4 * u + v) / (u * v * Real.sqrt (u * v) * (u + v) ^ 2)) * (C * u + D * v) ^ 4 =
      (27 * C + 10 * D) * (4 * u + v) * (C * u + D * v) ^ 4 /
        (10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) * (u * v * Real.sqrt (u * v) * (u + v) ^ 2)) := by
    field_simp
  rw [hlhs, le_div_iff₀ hden]
  have hSdef : 10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) * (u * v * Real.sqrt (u * v) * (u + v) ^ 2) =
      10 * (C ^ 2 * D ^ 2 * u * v * S) * (u + v) ^ 2 := by rw [hS]; ring
  rw [hSdef]
  nlinarith

theorem coupling_lower_5 {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (3125 / 108 : ℝ) ≤ phiF5 C D * ((u * v) * psiB7 u v) * (C * u + D * v) ^ 5 := by
  have hf := phiF5_lower hC hD
  have hb : 1 / (u ^ 2 * v ^ 2 * (u + v)) ≤ (u * v) * psiB7 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB7_lower hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    field_simp [hu.ne', hv.ne', (show (0 : ℝ) < u + v by positivity).ne']
  have hfb := mul_le_mul hf hb (by positivity) (phiF5_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : 0 ≤ (C * u + D * v) ^ 5))
  have hpoly (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : 3125 * X ^ 2 * Y ^ 3 ≤ 108 * (X + Y) ^ 5 := by
    have h : 108 * (X + Y) ^ 5 - 3125 * X ^ 2 * Y ^ 3 =
        (3 * X - 2 * Y) ^ 2 * (27 * Y ^ 3 + 216 * X * Y ^ 2 + 76 * X ^ 2 * Y + 12 * X ^ 3) := by ring
    have hnn : 0 ≤ 108 * (X + Y) ^ 5 - 3125 * X ^ 2 * Y ^ 3 := by rw [h]; positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hpoly (C * u) (D * v) (by positivity) (by positivity)) hC.le
  have h2 := mul_le_mul_of_nonneg_left (hpoly (D * v) (C * u) (by positivity) (by positivity)) hD.le
  have hcomb : 3125 * (C ^ 3 * D ^ 3 * (u ^ 2 * v ^ 2 * (u + v))) ≤ 108 * (C + D) * (C * u + D * v) ^ 5 := by
    have hsum : C * (3125 * (C * u) ^ 2 * (D * v) ^ 3) + D * (3125 * (D * v) ^ 2 * (C * u) ^ 3) =
        3125 * (C ^ 3 * D ^ 3 * (u ^ 2 * v ^ 2 * (u + v))) := by ring
    have hrhs : C * (108 * (C * u + D * v) ^ 5) + D * (108 * (D * v + C * u) ^ 5) =
        108 * (C + D) * (C * u + D * v) ^ 5 := by ring
    linarith
  have hden : 0 < C ^ 3 * D ^ 3 * (u ^ 2 * v ^ 2 * (u + v)) := by positivity
  have hlhs : (C + D) / (C ^ 3 * D ^ 3) * (1 / (u ^ 2 * v ^ 2 * (u + v))) * (C * u + D * v) ^ 5 =
      (C + D) * (C * u + D * v) ^ 5 / (C ^ 3 * D ^ 3 * (u ^ 2 * v ^ 2 * (u + v))) := by
    field_simp [hC.ne', hD.ne', hu.ne', hv.ne', (show (0 : ℝ) < u + v by positivity).ne']
  rw [hlhs, div_le_div_iff₀ (by norm_num) hden]; linarith

theorem coupling_lower_7 {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (823543 / 6912 : ℝ) ≤ phiF7 C D * ((u * v) * psiB9 u v) * (C * u + D * v) ^ 7 := by
  have hf := phiF7_lower hC hD
  have hb : 1 / (u ^ 3 * v ^ 3 * (u + v)) ≤ (u * v) * psiB9 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB9_lower hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    field_simp [hu.ne', hv.ne', (show (0 : ℝ) < u + v by positivity).ne']
  have hfb := mul_le_mul hf hb (by positivity) (phiF7_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : 0 ≤ (C * u + D * v) ^ 7))
  have hpoly (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : 823543 * X ^ 3 * Y ^ 4 ≤ 6912 * (X + Y) ^ 7 := by
    have h : 6912 * (X + Y) ^ 7 - 823543 * X ^ 3 * Y ^ 4 =
        (4 * X - 3 * Y) ^ 2 * (768 * Y ^ 5 + 7424 * X * Y ^ 4 + 34560 * X ^ 2 * Y ^ 3 + 14337 * X ^ 3 * Y ^ 2 + 3672 * X ^ 4 * Y +
432 * X ^ 5) := by ring
    have hnn : 0 ≤ 6912 * (X + Y) ^ 7 - 823543 * X ^ 3 * Y ^ 4 := by rw [h]; positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hpoly (C * u) (D * v) (by positivity) (by positivity)) hC.le
  have h2 := mul_le_mul_of_nonneg_left (hpoly (D * v) (C * u) (by positivity) (by positivity)) hD.le
  have hcomb : 823543 * (C ^ 4 * D ^ 4 * (u ^ 3 * v ^ 3 * (u + v))) ≤ 6912 * (C + D) * (C * u + D * v) ^ 7 := by
    have hsum : C * (823543 * (C * u) ^ 3 * (D * v) ^ 4) + D * (823543 * (D * v) ^ 3 * (C * u) ^ 4) =
        823543 * (C ^ 4 * D ^ 4 * (u ^ 3 * v ^ 3 * (u + v))) := by ring
    have hrhs : C * (6912 * (C * u + D * v) ^ 7) + D * (6912 * (D * v + C * u) ^ 7) =
        6912 * (C + D) * (C * u + D * v) ^ 7 := by ring
    linarith
  have hden : 0 < C ^ 4 * D ^ 4 * (u ^ 3 * v ^ 3 * (u + v)) := by positivity
  have hlhs : (C + D) / (C ^ 4 * D ^ 4) * (1 / (u ^ 3 * v ^ 3 * (u + v))) * (C * u + D * v) ^ 7 =
      (C + D) * (C * u + D * v) ^ 7 / (C ^ 4 * D ^ 4 * (u ^ 3 * v ^ 3 * (u + v))) := by
    field_simp [hC.ne', hD.ne', hu.ne', hv.ne', (show (0 : ℝ) < u + v by positivity).ne']
  rw [hlhs, div_le_div_iff₀ (by norm_num) hden]; linarith

theorem phiF5_lower2 {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (34 * C + 10 * D) / (10 * (C ^ 3 * D ^ 3)) ≤ phiF5 C D := by
  unfold phiF5
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hden : 0 < 10000 * C ^ 3 * D ^ 3 * (C + D) ^ 5 * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ 10 * P_F5 C D - 10000 * (34 * C + 10 * D) * (C + D) ^ 5 * Q_F C D := by
    have hid : (10 * P_F5 C D - 10000 * (34 * C + 10 * D) * (C + D) ^ 5 * Q_F C D) =
      100 * D ^ 8 + 753600 * C * D ^ 7 + 2882600 * C ^ 2 * D ^ 6 + 9114320 * C ^ 3 * D ^ 5 +
      9222000 * C ^ 4 * D ^ 4 + 16756160 * C ^ 5 * D ^ 3 + 6532800 * C ^ 6 * D ^ 2 +
      1462000 * C ^ 7 * D + 1830 * C ^ 8 := by
      unfold P_F5 Q_F; ring
    have h3 : 0 ≤ (10 * P_F5 C D - 10000 * (34 * C + 10 * D) * (C + D) ^ 5 * Q_F C D) := by
      rw [hid]; positivity
    exact h3
  have hm : 0 ≤ C ^ 3 * D ^ 3 := by positivity
  nlinarith [mul_nonneg hpol hm]

theorem psiB7_lower2 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (34 * u + 10 * v) / (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2)) ≤ psiB7 u v := by
  unfold psiB7
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hden : 0 < 10000 * u ^ 3 * v ^ 3 * (u + v) ^ 7 * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ 10 * P_B7 u v - 10000 * (34 * u + 10 * v) * (u + v) ^ 5 * Q_B u v := by
    have hid : (10 * P_B7 u v - 10000 * (34 * u + 10 * v) * (u + v) ^ 5 * Q_B u v) =
      100 * v ^ 8 + 866080 * u * v ^ 7 + 6490640 * u ^ 2 * v ^ 6 + 21011920 * u ^ 3 * v ^ 5 +
      40628700 * u ^ 4 * v ^ 4 + 39842720 * u ^ 5 * v ^ 3 + 21515800 * u ^ 6 * v ^ 2 +
      4919920 * u ^ 7 * v + 285850 * u ^ 8 := by
      unfold P_B7 Q_B; ring
    have h3 : 0 ≤ (10 * P_B7 u v - 10000 * (34 * u + 10 * v) * (u + v) ^ 5 * Q_B u v) := by
      rw [hid]; positivity
    exact h3
  have hm : 0 ≤ u ^ 3 * v ^ 3 * (u + v) ^ 2 := by positivity
  nlinarith [mul_nonneg hpol hm]

theorem phiF7_lower2 {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (45 * C + 10 * D) / (10 * (C ^ 4 * D ^ 4)) ≤ phiF7 C D := by
  unfold phiF7
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hden : 0 < 10000 * C ^ 4 * D ^ 4 * (C + D) ^ 5 * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ 10 * P_F7 C D - 10000 * (45 * C + 10 * D) * (C + D) ^ 5 * Q_F C D := by
    have hid : (C + D) ^ 5 * (10 * P_F7 C D - 10000 * (45 * C + 10 * D) * (C + D) ^ 5 * Q_F C D) =
      100 * D ^ 13 + 375860 * C * D ^ 12 + 1722160 * C ^ 2 * D ^ 11 +
      3220240 * C ^ 3 * D ^ 10 + 864600 * C ^ 4 * D ^ 9 + 3369880 * C ^ 5 * D ^ 8 +
      50182920 * C ^ 6 * D ^ 7 + 145015480 * C ^ 7 * D ^ 6 + 197884290 * C ^ 8 * D ^ 5 +
      149722650 * C ^ 9 * D ^ 4 + 64974980 * C ^ 10 * D ^ 3 + 15819060 * C ^ 11 * D ^ 2 +
      1940070 * C ^ 12 * D + 45950 * C ^ 13 := by
      unfold P_F7 Q_F; ring
    have h3 : 0 ≤ (C + D) ^ 5 * (10 * P_F7 C D - 10000 * (45 * C + 10 * D) * (C + D) ^ 5 * Q_F C D) := by
      rw [hid]; positivity
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h3
  have hm : 0 ≤ C ^ 4 * D ^ 4 := by positivity
  nlinarith [mul_nonneg hpol hm]

theorem psiB9_lower2 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (45 * u + 10 * v) / (10 * (u ^ 4 * v ^ 4 * (u + v) ^ 2)) ≤ psiB9 u v := by
  unfold psiB9
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hden : 0 < 10000 * u ^ 4 * v ^ 4 * (u + v) ^ 7 * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ 10 * P_B9 u v - 10000 * (45 * u + 10 * v) * (u + v) ^ 5 * Q_B u v := by
    have hid : (u + v) ^ 1 * (10 * P_B9 u v - 10000 * (45 * u + 10 * v) * (u + v) ^ 5 * Q_B u v) =
      100 * v ^ 9 + 492340 * u * v ^ 8 + 1570640 * u ^ 2 * v ^ 7 + 477120 * u ^ 3 * v ^ 6 +
      4770220 * u ^ 4 * v ^ 5 + 19935020 * u ^ 5 * v ^ 4 + 29078000 * u ^ 6 * v ^ 3 +
      19479200 * u ^ 7 * v ^ 2 + 5307290 * u ^ 8 * v + 342570 * u ^ 9 := by
      unfold P_B9 Q_B; ring
    have h3 : 0 ≤ (u + v) ^ 1 * (10 * P_B9 u v - 10000 * (45 * u + 10 * v) * (u + v) ^ 5 * Q_B u v) := by
      rw [hid]; positivity
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h3
  have hm : 0 ≤ u ^ 4 * v ^ 4 * (u + v) ^ 2 := by positivity
  nlinarith [mul_nonneg hpol hm]

theorem coupling_lower_5b {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (10625 / 108 : ℝ) ≤ phiF5 C D * ((u * v) * psiB7 u v) * (C * u + D * v) ^ 5 := by
  have hf := phiF5_lower2 hC hD
  have hb : (34 * u + 10 * v) / (10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2)) ≤ (u * v) * psiB7 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB7_lower2 hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    field_simp
  have hfb := mul_le_mul hf hb (by positivity) (phiF5_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : 0 ≤ (C * u + D * v) ^ 5))
  have hpoly (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : 3125 * X ^ 2 * Y ^ 3 ≤ 108 * (X + Y) ^ 5 := by
    have h : 108 * (X + Y) ^ 5 - 3125 * X ^ 2 * Y ^ 3 =
        (3 * X - 2 * Y) ^ 2 * (27 * Y ^ 3 + 216 * X * Y ^ 2 + 76 * X ^ 2 * Y + 12 * X ^ 3) := by ring
    have hnn : 0 ≤ 108 * (X + Y) ^ 5 - 3125 * X ^ 2 * Y ^ 3 := by rw [h]; positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hpoly (C * u) (D * v) (by positivity) (by positivity)) hC.le
  have h2 := mul_le_mul_of_nonneg_left (hpoly (D * v) (C * u) (by positivity) (by positivity)) hD.le
  have hw : 3125 * (C ^ 3 * D ^ 3 * u ^ 2 * v ^ 2) * (34 * v + 10 * u) ≤
      108 * (34 * C + 10 * D) * (C * u + D * v) ^ 5 := by
    have e3 : D * (108 * (D * v + C * u) ^ 5) = D * (108 * (C * u + D * v) ^ 5) := by ring
    rw [e3] at h2
    nlinarith
  have hquad : (34 * 10 : ℝ) * (u + v) ^ 2 ≤ (34 * v + 10 * u) * (34 * u + 10 * v) := by
    nlinarith [mul_pos hu hv, sq_nonneg u, sq_nonneg v]
  have hA : 0 ≤ (3125 : ℝ) * (C ^ 3 * D ^ 3 * u ^ 2 * v ^ 2) := by positivity
  have hchain : (3125 : ℝ) * (C ^ 3 * D ^ 3 * u ^ 2 * v ^ 2) * ((34 * 10 : ℝ) * (u + v) ^ 2) ≤
      108 * (34 * C + 10 * D) * (34 * u + 10 * v) * (C * u + D * v) ^ 5 := by
    have h5 := mul_le_mul_of_nonneg_left hquad hA
    have h4 : 0 ≤ 34 * u + 10 * v := by positivity
    have h6 := mul_le_mul_of_nonneg_right hw h4
    nlinarith
  have hden : 0 < 10 * (C ^ 3 * D ^ 3) * (10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2)) := by positivity
  have hlhs : (34 * C + 10 * D) / (10 * (C ^ 3 * D ^ 3)) *
      ((34 * u + 10 * v) / (10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2))) * (C * u + D * v) ^ 5 =
      (34 * C + 10 * D) * (34 * u + 10 * v) * (C * u + D * v) ^ 5 /
        (10 * (C ^ 3 * D ^ 3) * (10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2))) := by
    field_simp
  rw [hlhs, le_div_iff₀ hden]
  nlinarith

theorem coupling_lower_7b {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (823543 / 1536 : ℝ) ≤ phiF7 C D * ((u * v) * psiB9 u v) * (C * u + D * v) ^ 7 := by
  have hf := phiF7_lower2 hC hD
  have hb : (45 * u + 10 * v) / (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2)) ≤ (u * v) * psiB9 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB9_lower2 hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    field_simp
  have hfb := mul_le_mul hf hb (by positivity) (phiF7_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : 0 ≤ (C * u + D * v) ^ 7))
  have hpoly (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : 823543 * X ^ 3 * Y ^ 4 ≤ 6912 * (X + Y) ^ 7 := by
    have h : 6912 * (X + Y) ^ 7 - 823543 * X ^ 3 * Y ^ 4 =
        (4 * X - 3 * Y) ^ 2 * (768 * Y ^ 5 + 7424 * X * Y ^ 4 + 34560 * X ^ 2 * Y ^ 3 + 14337 * X ^ 3 * Y ^ 2 + 3672 * X ^ 4 * Y +
432 * X ^ 5) := by ring
    have hnn : 0 ≤ 6912 * (X + Y) ^ 7 - 823543 * X ^ 3 * Y ^ 4 := by rw [h]; positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hpoly (C * u) (D * v) (by positivity) (by positivity)) hC.le
  have h2 := mul_le_mul_of_nonneg_left (hpoly (D * v) (C * u) (by positivity) (by positivity)) hD.le
  have hw : 823543 * (C ^ 4 * D ^ 4 * u ^ 3 * v ^ 3) * (45 * v + 10 * u) ≤
      6912 * (45 * C + 10 * D) * (C * u + D * v) ^ 7 := by
    have e3 : D * (6912 * (D * v + C * u) ^ 7) = D * (6912 * (C * u + D * v) ^ 7) := by ring
    rw [e3] at h2
    nlinarith
  have hquad : (45 * 10 : ℝ) * (u + v) ^ 2 ≤ (45 * v + 10 * u) * (45 * u + 10 * v) := by
    nlinarith [mul_pos hu hv, sq_nonneg u, sq_nonneg v]
  have hA : 0 ≤ (823543 : ℝ) * (C ^ 4 * D ^ 4 * u ^ 3 * v ^ 3) := by positivity
  have hchain : (823543 : ℝ) * (C ^ 4 * D ^ 4 * u ^ 3 * v ^ 3) * ((45 * 10 : ℝ) * (u + v) ^ 2) ≤
      6912 * (45 * C + 10 * D) * (45 * u + 10 * v) * (C * u + D * v) ^ 7 := by
    have h5 := mul_le_mul_of_nonneg_left hquad hA
    have h4 : 0 ≤ 45 * u + 10 * v := by positivity
    have h6 := mul_le_mul_of_nonneg_right hw h4
    nlinarith
  have hden : 0 < 10 * (C ^ 4 * D ^ 4) * (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2)) := by positivity
  have hlhs : (45 * C + 10 * D) / (10 * (C ^ 4 * D ^ 4)) *
      ((45 * u + 10 * v) / (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2))) * (C * u + D * v) ^ 7 =
      (45 * C + 10 * D) * (45 * u + 10 * v) * (C * u + D * v) ^ 7 /
        (10 * (C ^ 4 * D ^ 4) * (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2))) := by
    field_simp
  rw [hlhs, le_div_iff₀ hden]
  nlinarith

def powHalfHi (n : Nat) : ℝ :=
  if n % 2 = 0 then (2 : ℝ) ^ (n / 2) else (14143 / 10000 : ℝ) * (2 : ℝ) ^ (n / 2)

theorem powHalfHi_pos (n : Nat) : 0 < powHalfHi n := by
  unfold powHalfHi; split_ifs <;> positivity

theorem pow_le_powHalfHi_sq (n : Nat) : (2 : ℝ) ^ n ≤ (powHalfHi n) ^ 2 := by
  unfold powHalfHi
  split_ifs with h
  · rw [← pow_mul, show n / 2 * 2 = n by omega]
  · rw [mul_pow, ← pow_mul, show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n / 2 * 2) by
      rw [← pow_succ', show n / 2 * 2 + 1 = n by omega]]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

structure FwdSpec where
  a : Nat
  ha : 4 ≤ a
  phi : ℝ → ℝ → ℝ
  rho : ℝ
  rhoEO : ℝ
  hrho_nn : 0 ≤ rho
  hrhoEO_nn : 0 ≤ rhoEO
  hpos : ∀ C D : ℝ, 0 < C → 0 < D → 0 < phi C D
  hcontract : ∀ C D : ℝ, 0 < C → 0 < D → phi (2 * C) D + phi (2 * C) (C + D) + phi (2 * D) (C + D) ≤ rho * phi C D
  heo0 : ∀ C D : ℝ, 0 < D → D ≤ C → phi (2 * C) D + phi (2 * C) (C + D) ≤ rhoEO * phi C D
  hinv : ∀ C D M Mh : ℝ, 0 < C → 0 < D → 0 < M → 0 < Mh → C * D ≤ M → M ^ (a - 2) ≤ Mh ^ 2 →
    1 / (C * D) ≤ (Mh / 2) * phi C D

def fwdSpec4 : FwdSpec where
  a := 4
  ha := by decide
  phi := phiF4
  rho := rhoF4
  rhoEO := rhoEO4
  hrho_nn := by unfold rhoF4; norm_num
  hrhoEO_nn := by unfold rhoEO4; norm_num
  hpos := fun _ _ hC hD => phiF4_pos hC hD
  hcontract := fun _ _ hC hD => phiF4_contract hC hD
  heo0 := fun _ _ hD hCD => phiF4_eo0_contract hD hCD
  hinv := fun _ _ _ _ hC hD hM hMh hCD hsq => inv_prod_le_phiF4 hC hD hM hMh hCD hsq

def fwdSpec5 : FwdSpec where
  a := 5
  ha := by decide
  phi := phiF5
  rho := rhoF5
  rhoEO := rhoEO5
  hrho_nn := by unfold rhoF5; norm_num
  hrhoEO_nn := by unfold rhoEO5; norm_num
  hpos := fun _ _ hC hD => phiF5_pos hC hD
  hcontract := fun _ _ hC hD => phiF5_contract hC hD
  heo0 := fun _ _ hD hCD => phiF5_eo0_contract hD hCD
  hinv := fun _ _ _ _ hC hD hM hMh hCD hsq => inv_prod_le_odd_aux 3 hC hD hM hMh hCD hsq (by decide) (phiF5_lower hC hD)

def fwdSpec7 : FwdSpec where
  a := 7
  ha := by decide
  phi := phiF7
  rho := rhoF7
  rhoEO := rhoEO7
  hrho_nn := by unfold rhoF7; norm_num
  hrhoEO_nn := by unfold rhoEO7; norm_num
  hpos := fun _ _ hC hD => phiF7_pos hC hD
  hcontract := fun _ _ hC hD => phiF7_contract hC hD
  heo0 := fun _ _ hD hCD => phiF7_eo0_contract hD hCD
  hinv := fun _ _ _ _ hC hD hM hMh hCD hsq => inv_prod_le_odd_aux 4 hC hD hM hMh hCD hsq (by decide) (phiF7_lower hC hD)

def fwdSpec9 : FwdSpec where
  a := 9
  ha := by decide
  phi := phiF9
  rho := rhoF9
  rhoEO := rhoEO9
  hrho_nn := by unfold rhoF9; norm_num
  hrhoEO_nn := by unfold rhoEO9; norm_num
  hpos := fun _ _ hC hD => phiF9_pos hC hD
  hcontract := fun _ _ hC hD => phiF9_contract hC hD
  heo0 := fun _ _ hD hCD => phiF9_eo0_contract hD hCD
  hinv := fun _ _ _ _ hC hD hM hMh hCD hsq => inv_prod_le_odd_aux 5 hC hD hM hMh hCD hsq (by decide) (phiF9_lower hC hD)

structure BackSpec where
  fwd : FwdSpec
  psiB : ℝ → ℝ → ℝ
  rhoB : ℝ
  qL : ℝ
  K : ℝ
  hrhoB_nn : 0 ≤ rhoB
  hqL_pos : 0 < qL
  hqL_lt1 : qL < 1
  hrhoB_lt_qL : rhoB < qL
  hK_pos : 0 < K
  hpsi_pos : ∀ u v : ℝ, 0 < u → 0 < v → 0 < psiB u v
  hpsi_contract : ∀ u v : ℝ, 0 < u → 0 < v → psiB (2 * u) v + psiB (2 * u + v) v + psiB v (2 * u + v) ≤ rhoB * psiB u v
  hcoup : ∀ C D u v : ℝ, 0 < C → 0 < D → 0 < u → 0 < v →
    K ≤ fwd.phi C D * ((u * v) * psiB u v) * (C * u + D * v) ^ fwd.a

def backSpec4 : BackSpec where
  fwd := fwdSpec4; psiB := psiB6; rhoB := rhoB6; qL := 45 / 100; K := 380727 / 10000
  hrhoB_nn := by unfold rhoB6; norm_num
  hqL_pos := by norm_num
  hqL_lt1 := by norm_num
  hrhoB_lt_qL := by unfold rhoB6; norm_num
  hK_pos := by norm_num
  hpsi_pos := fun _ _ hu hv => psiB6_pos hu hv
  hpsi_contract := fun _ _ hu hv => psiB6_contract hu hv
  hcoup := fun _ _ _ _ hC hD hu hv => coupling_lower_4b hC hD hu hv

def backSpec5 : BackSpec where
  fwd := fwdSpec5; psiB := psiB7; rhoB := rhoB7; qL := 37 / 100; K := 10625 / 108
  hrhoB_nn := by unfold rhoB7; norm_num
  hqL_pos := by norm_num
  hqL_lt1 := by norm_num
  hrhoB_lt_qL := by unfold rhoB7; norm_num
  hK_pos := by norm_num
  hpsi_pos := fun _ _ hu hv => psiB7_pos hu hv
  hpsi_contract := fun _ _ hu hv => psiB7_contract hu hv
  hcoup := fun _ _ _ _ hC hD hu hv => coupling_lower_5b hC hD hu hv

def backSpec7 : BackSpec where
  fwd := fwdSpec7; psiB := psiB9; rhoB := rhoB9; qL := 26 / 100; K := 823543 / 1536
  hrhoB_nn := by unfold rhoB9; norm_num
  hqL_pos := by norm_num
  hqL_lt1 := by norm_num
  hrhoB_lt_qL := by unfold rhoB9; norm_num
  hK_pos := by norm_num
  hpsi_pos := fun _ _ hu hv => psiB9_pos hu hv
  hpsi_contract := fun _ _ hu hv => psiB9_contract hu hv
  hcoup := fun _ _ _ _ hC hD hu hv => coupling_lower_7b hC hD hu hv

/-! ### 6. Trajectory decomposition, Option 1 & Option 2 fibers, `BadS_k0`, and `BadDrop` -/

theorem p_pos : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
theorem p_odd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
theorem p_lt_256 : ECDSAAdd.p < 2 ^ 256 := by norm_num [ECDSAAdd.p]
theorem p_gt_255 : 2 ^ 255 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]

attribute [local irreducible] Nat.iterate pathsOf
  phiF3 phiF4 phiF5 phiF7 phiF9 psiB6 psiB7 psiB9
  P_F3 P_F4 P_F5 P_F7 P_F9 P_B6 P_B7 P_B9 Q_F Q_B

theorem canonical_coprime_p {x : Nat} (hx0 : 0 < x) (hxp : x < ECDSAAdd.p) : x.Coprime ECDSAAdd.p :=
  (ECDSAAdd.Secp256k1.p_prime.coprime_iff_not_dvd.mpr
    (fun hd => (Nat.not_le_of_lt hxp) (Nat.le_of_dvd hx0 hd))).symm

theorem exists_term_time (S : Nat) (hS : S ≤ 512) {x : Nat} (hx0 : 0 < x) (hxp : x < ECDSAAdd.p)
    (hbad : (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u ≠ 0) :
    ∃ L : Nat, S + 1 ≤ L ∧ L ≤ 512 ∧
      SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ ∧
      (SkywalkNat.step^[L] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := by
  have h512 := (SkywalkNat.terminates_2n ECDSAAdd.p x 256 p_pos hx0 p_odd p_lt_256 (hxp.trans p_lt_256)
    (canonical_coprime_p hx0 hxp)).1
  let P : Nat → Prop := fun n => (SkywalkNat.step^[n] (SkywalkNat.init x ECDSAAdd.p)).u = 0
  have hex : ∃ n, P n := ⟨512, h512⟩
  let L := Nat.find hex
  have hPL : (SkywalkNat.step^[L] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := Nat.find_spec hex
  have hL_le : L ≤ 512 := Nat.find_min' hex h512
  have hL_gt : S < L := by
    by_contra hle
    have hSt : (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := by
      have hrew : S = (S - L) + L := by omega
      rw [hrew, Function.iterate_add_apply]; exact iter_of_u_zero hPL (S - L)
    exact hbad hSt
  have hprev_ne : (SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p)).u ≠ 0 := Nat.find_min hex (by omega)
  set z := SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p)
  have hvalid := SkywalkNat.iter_valid (L - 1) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have hg : z.u.gcd z.v = 1 := hvalid.2.2.trans (canonical_coprime_p hx0 hxp)
  have hstep_z : (SkywalkNat.step z).u = 0 := by
    rw [show L = (L - 1) + 1 by omega, Function.iterate_succ_apply'] at hPL; exact hPL
  have huv : z.u = z.v := by
    change z.u ≠ 0 at hprev_ne
    have hvodd : z.v % 2 = 1 := hvalid.2.1
    unfold SkywalkNat.step at hstep_z; rw [if_neg hprev_ne] at hstep_z
    split_ifs at hstep_z with he hle <;> (dsimp at hstep_z; omega)
  have hv1 : z.v = 1 := by rw [huv, Nat.gcd_self] at hg; exact hg
  exact ⟨L, by omega, hL_le, SkywalkNat.State.ext (huv.trans hv1) hv1, hPL⟩

theorem finset_toFinset_sum_le_list_sum {β : Type} [DecidableEq β]
    (bs : List β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ bs.toFinset, g b ≤ (bs.map g).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hm : b ∈ bs.toFinset
    · rw [Finset.insert_eq_of_mem hm]; linarith [hg b]
    · rw [Finset.sum_insert hm]; linarith

theorem card_le_list_sum_fiber {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (bs : List β) (f : α → β) (hf : ∀ a ∈ S, f a ∈ bs) :
    (S.card : ℝ) ≤ (bs.map (fun b => ((S.filter (fun a => f a = b)).card : ℝ))).sum := by
  have h1 : S.card = ∑ b ∈ bs.toFinset, (S.filter (fun a => f a = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter]
      exact ⟨fun ha => ⟨f a, hf a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro a ha1 ha2; exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
  rw [h1, Nat.cast_sum]
  exact finset_toFinset_sum_le_list_sum bs _ (fun _ => Nat.cast_nonneg _)

theorem forward_prefix_fiber_card (S : Finset Nat) (hS_sub : ∀ x ∈ S, 0 < x ∧ x < ECDSAAdd.p)
    (t : Nat) (γ : List StepKind)
    (hγ_eq : ∀ x ∈ S, traceKinds (SkywalkNat.init x ECDSAAdd.p) t = γ ∧
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hC : 0 < (runF (0, 1) γ).1) (hD : 0 < (runF (0, 1) γ).2)
    (hcop : (runF (0, 1) γ).1.Coprime (runF (0, 1) γ).2) :
    S.card ≤ ECDSAAdd.p / ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) + 1 := by
  set C := (runF (0, 1) γ).1
  set D := (runF (0, 1) γ).2
  let f : Nat → Nat := fun x => (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
  let T := (Finset.Ioo 0 ECDSAAdd.p).filter (fun v => ∃ u > 0, C * u + D * v = ECDSAAdd.p)
  have hmem : ∀ x ∈ S, f x ∈ T := by
    intro x hx
    obtain ⟨htr, hu_pos⟩ := hγ_eq x hx
    have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
    have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
      iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu_pos)
    have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
    rw [htr] at hB
    have hdot := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u (f x)
    rw [hB] at hdot
    simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
    have hv_lt : f x < ECDSAAdd.p := by
      have h1 : 1 ≤ C * (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u := Nat.mul_pos hC hu_pos
      have h2 : f x ≤ D * f x := Nat.le_mul_of_pos_left _ hD
      change C * (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u + D * f x = ECDSAAdd.p at hdot; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hval.1, hv_lt⟩,
      (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u, hu_pos, hdot⟩
  have hinj : Set.InjOn f (S : Set Nat) := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    obtain ⟨htr₁, hu₁⟩ := hγ_eq x₁ (Finset.mem_coe.mp hx₁)
    obtain ⟨htr₂, hu₂⟩ := hγ_eq x₂ (Finset.mem_coe.mp hx₂)
    have hB₁ := runB_traceKinds (SkywalkNat.init x₁ ECDSAAdd.p) t p_pos p_odd
      (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu₁))
    have hB₂ := runB_traceKinds (SkywalkNat.init x₂ ECDSAAdd.p) t p_pos p_odd
      (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu₂))
    rw [htr₁] at hB₁; rw [htr₂] at hB₂
    have hd₁ := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u (f x₁)
    have hd₂ := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u (f x₂)
    rw [hB₁] at hd₁; rw [hB₂] at hd₂
    simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hd₁ hd₂
    have hueq : (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u =
        (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u := by
      have : C * (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u =
          C * (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u := by
        change C * (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u + D * f x₁ = ECDSAAdd.p at hd₁
        change C * (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u + D * f x₂ = ECDSAAdd.p at hd₂
        rw [hfeq] at hd₁; omega
      exact Nat.eq_of_mul_eq_mul_left hC this
    have h0 : (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u, f x₁) γ).1 = (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u, f x₂) γ).1 := by rw [hueq, hfeq]
    have h1 : (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u, f x₁) γ).1 = x₁ := by
      change (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u, (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v) γ).1 = x₁
      rw [hB₁]; rfl
    have h2 : (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u, f x₂) γ).1 = x₂ := by
      change (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u, (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v) γ).1 = x₂
      rw [hB₂]; rfl
    rw [h1, h2] at h0; exact h0
  exact (Finset.card_le_card_of_injOn f (fun x hx => Finset.mem_coe.mpr (hmem x (Finset.mem_coe.mp hx))) hinj).trans
    (linear_diophantine_card C D ECDSAAdd.p hC hD hcop)

theorem forward_opt2_fiber_card (S : Finset Nat) (k0 m : Nat) (hk0 : 1 ≤ k0)
    (γ1 γ2 : List StepKind) (hγ1_len : γ1.length = k0 - 1) (hγ2_len : γ2.length = m)
    (hC1 : (runF (2, 1) γ1).1 = 2 ^ k0) (hD1_lt : (runF (2, 1) γ1).2 < 2 ^ k0)
    (hγ_eq : ∀ x ∈ S, 0 < x ∧ x < ECDSAAdd.p ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0 + m) = (List.replicate k0 .E ++ [.O1]) ++ γ1 ++ γ2 ∧
      0 < (SkywalkNat.step^[2 * k0 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
       (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0 < 2 * ECDSAAdd.p) :
    let D0 := (runF (2, 1) γ1).2
    let C' := (runF (1, 1) γ2).1
    let D' := (runF (1, 1) γ2).2
    (S.card : ℝ) ≤ (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * (D0 : ℝ) * (C' : ℝ) * (D' : ℝ)) + 1 := by
  dsimp only
  set t := 2 * k0 + m
  set pref : List StepKind := List.replicate k0 StepKind.E ++ [StepKind.O1]
  set γ := pref ++ γ1 ++ γ2
  set D0 := (runF (2, 1) γ1).2
  set C' := (runF (1, 1) γ2).1
  set D' := (runF (1, 1) γ2).2
  have hD0_pos : 0 < D0 := (runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)).2
  have hCD'_pos := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
  have hrunF_pref : runF (0, 1) pref = (2, 1) := by
    have hrep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
    rw [runF_append, hrep]; rfl
  have hF_eq : runF (0, 1) γ = runF (2 ^ k0, D0) γ2 := by
    rw [show γ = pref ++ γ1 ++ γ2 from rfl, runF_append, runF_append, hrunF_pref,
        show runF (2, 1) γ1 = (2 ^ k0, D0) from Prod.ext hC1 rfl]
  set C := (runF (0, 1) γ).1
  set D := (runF (0, 1) γ).2
  have hCD_pos : 0 < C ∧ 0 < D := by
    rw [show C = (runF (2 ^ k0, D0) γ2).1 by rw [← hF_eq], show D = (runF (2 ^ k0, D0) γ2).2 by rw [← hF_eq]]
    exact runF_pos γ2 (Nat.two_pow_pos k0) hD0_pos
  have hD_ge : D0 * D' ≤ D := by
    have h1 := (runF_mono_2 γ2 (C₁ := D0 * 1) (C₂ := 2 ^ k0) (D₁ := D0 * 1) (D₂ := D0) (by omega) (by omega)).2
    rw [runF_mul] at h1
    simpa only [D, hF_eq] using h1
  have hcop : C.Coprime D := by
    have h1 := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
    have h2 : runF (0, 1) γ = runF (2, 1) (γ1 ++ γ2) := by
      rw [show γ = pref ++ γ1 ++ γ2 from rfl, List.append_assoc, runF_append, hrunF_pref]
    simpa only [C, D, h2] using h1
  -- Set `B := (2 * p - 1) / (2^k0 * C') + 1` so `u_t < B` and `(B - 1) / D ≤ 2 * p / (2^k0 * D0 * C' * D')`!
  -- Even simpler: use `B := (2 * p + 2^k0 * C' - 1) / (2^k0 * C')`? Wait: if `u_t * (2^k0 * C') < 2 * p`, then
  -- `u_t ≤ (2 * p - 1) / (2^k0 * C') < (2 * p - 1) / (2^k0 * C') + 1`!
  -- Wait: in `linear_diophantine_bounded_card`, if `B = 2 * p / (2^k0 * C') + 1`, wait:
  -- if `2^k0 * C' ∣ 2 * p`, `u_t * (2^k0 * C') < 2 * p` implies `u_t < 2 * p / (2^k0 * C')`!
  -- Even cleaner: let `B := (2 * ECDSAAdd.p - 1) / (2 ^ k0 * C') + 1`!
  -- Check: `u_t * (2^k0 * C') < 2 * p` ↔ `u_t * (2^k0 * C') ≤ 2 * p - 1` ↔ `u_t ≤ (2 * p - 1) / (2^k0 * C')` ↔ `u_t < B`!
  -- And `B / D = ((2 * p - 1) / (2^k0 * C') + 1) / D`: wait, `+1` inside `/ D` could add `1` if `D = 1`!
  -- Better: `linear_diophantine_bounded_card` with `u ≤ M` directly? Look at `linear_diophantine_bounded_card`:
  -- In `linear_diophantine_bounded_card`: `(u - u0) / D * D ≤ u - u0 < u` (since `u0 ≥ 1`!!)!
  -- WAIT A SECOND! `u0 ∈ Ioo 0 N` means `1 ≤ u0`, so `u - u0 < u ≤ (2 * p - 1) / (2^k0 * C')`!
  -- Even simpler: `(u - u0) * (2^k0 * C') < u * (2^k0 * C') < 2 * p`, so `(u - u0) / D * (2^k0 * C' * D) < 2 * p`!
  -- Let's prove `S.card ≤ (2 * ECDSAAdd.p) / (2 ^ k0 * D0 * C' * D') + 1` DIRECTLY in 15 lines!
  set M_den : Nat := 2 ^ k0 * D0 * C' * D'
  have hM_pos : 0 < M_den := by dsimp [M_den]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos k0) hD0_pos) hCD'_pos.1) hCD'_pos.2
  have hcard_nat : S.card ≤ 2 * ECDSAAdd.p / M_den + 1 := by
    let f : Nat → Nat := fun x => (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
    let T := (Finset.Ioo 0 ECDSAAdd.p).filter (fun u => u * (2 ^ k0 * C') < 2 * ECDSAAdd.p ∧ ∃ v > 0, C * u + D * v = ECDSAAdd.p)
    have hmem : ∀ x ∈ S, f x ∈ T := by
      intro x hx
      obtain ⟨_, _, htr, hu_pos, hsum_lt⟩ := hγ_eq x hx
      have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
        iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu_pos)
      have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
      rw [htr] at hB
      have hdot := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      change runB _ γ = _ at hB
      rw [hB] at hdot
      rw [show (SkywalkNat.init x ECDSAAdd.p).v = ECDSAAdd.p from rfl] at hdot
      simp only [zero_mul, one_mul, zero_add] at hdot
      -- Also `C' * u_t + D' * v_t = u_{2k0} + v_{2k0}`!
      have hval2 := SkywalkNat.iter_valid (2 * k0) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have htr_m : traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m = γ2 := by
        have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m
        rw [htr] at h1
        have hl1 : (traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0)).length = (pref ++ γ1).length := by
          rw [traceKinds_length, List.length_append, show pref.length = k0 + 1 by simp [pref], hγ1_len]; omega
        exact (List.append_inj h1 hl1.symm).2.symm
      have halive2 : ∀ i < m, 0 < (SkywalkNat.step^[i] (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p))).u := fun i hi => by
        rw [← Function.iterate_add_apply]
        exact iter_alive_of_u_ne_zero _ (show i + 2 * k0 ≤ t by omega) (Nat.ne_of_gt hu_pos)
      have hB2 := runB_traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m hval2.1 hval2.2.1 halive2
      rw [htr_m, ← Function.iterate_add_apply, show m + 2 * k0 = t by omega] at hB2
      have hdot2 := runF_runB_dot γ2 1 1 (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      rw [hB2] at hdot2; simp only [one_mul] at hdot2
      have hu_lt_p : f x < ECDSAAdd.p := by
        have h1 : 1 ≤ D * (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v := Nat.mul_pos hCD_pos.2 hval.1
        have h2 : f x ≤ C * f x := Nat.le_mul_of_pos_left _ hCD_pos.1
        change C * f x + D * _ = ECDSAAdd.p at hdot; omega
      have hu_bound : f x * (2 ^ k0 * C') < 2 * ECDSAAdd.p := by
        have hle : C' * f x ≤ (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
            (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v := by
          change C' * f x + D' * _ = _ at hdot2; omega
        have hm := Nat.mul_le_mul_right (2 ^ k0) hle
        nlinarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hu_pos, hu_lt_p⟩, hu_bound,
        (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v, hval.1, hdot⟩
    have hinj : Set.InjOn f (S : Set Nat) := by
      intro x₁ hx₁ x₂ hx₂ hfeq
      obtain ⟨_, _, htr₁, hu₁, _⟩ := hγ_eq x₁ (Finset.mem_coe.mp hx₁)
      obtain ⟨_, _, htr₂, hu₂, _⟩ := hγ_eq x₂ (Finset.mem_coe.mp hx₂)
      have hB₁ := runB_traceKinds (SkywalkNat.init x₁ ECDSAAdd.p) t p_pos p_odd
        (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu₁))
      have hB₂ := runB_traceKinds (SkywalkNat.init x₂ ECDSAAdd.p) t p_pos p_odd
        (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu₂))
      rw [htr₁] at hB₁; rw [htr₂] at hB₂
      change runB _ γ = _ at hB₁; change runB _ γ = _ at hB₂
      have hd₁ := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v
      have hd₂ := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v
      rw [hB₁] at hd₁; rw [hB₂] at hd₂
      rw [show (SkywalkNat.init x₁ ECDSAAdd.p).v = ECDSAAdd.p from rfl] at hd₁
      rw [show (SkywalkNat.init x₂ ECDSAAdd.p).v = ECDSAAdd.p from rfl] at hd₂
      simp only [zero_mul, one_mul, zero_add] at hd₁ hd₂
      have hveq : (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v =
          (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v := by
        have : D * (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v =
            D * (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v := by
          change C * f x₁ + D * _ = ECDSAAdd.p at hd₁
          change C * f x₂ + D * _ = ECDSAAdd.p at hd₂
          rw [hfeq] at hd₁; omega
        exact Nat.eq_of_mul_eq_mul_left hCD_pos.2 this
      have h0 : (runB (f x₁, (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v) γ).1 = (runB (f x₂, (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v) γ).1 := by rw [hfeq, hveq]
      have h1 : (runB (f x₁, (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v) γ).1 = x₁ := by rw [hB₁]; rfl
      have h2 : (runB (f x₂, (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v) γ).1 = x₂ := by rw [hB₂]; rfl
      rw [h1, h2] at h0; exact h0
    have hT_card : T.card ≤ 2 * ECDSAAdd.p / M_den + 1 := by
      by_cases hne : T.Nonempty
      · let u0 := T.min' hne
        have hu0_mem : u0 ∈ T := Finset.min'_mem T hne
        obtain ⟨_, v0, _, heq0⟩ := (Finset.mem_filter.mp hu0_mem).2
        have hinjT : Set.InjOn (fun u => (u - u0) / D) (T : Set Nat) := by
          intro u₁ hu₁ u₂ hu₂ heq
          have hu₁' : u₁ ∈ T := Finset.mem_coe.mp hu₁
          have hu₂' : u₂ ∈ T := Finset.mem_coe.mp hu₂
          have hle₁ : u0 ≤ u₁ := Finset.min'_le T u₁ hu₁'
          have hle₂ : u0 ≤ u₂ := Finset.min'_le T u₂ hu₂'
          obtain ⟨_, v₁, _, heq₁⟩ := (Finset.mem_filter.mp hu₁').2
          obtain ⟨_, v₂, _, heq₂⟩ := (Finset.mem_filter.mp hu₂').2
          have hdvd₁ : D ∣ (u₁ - u0) := by
            have hm : (u₁ - u0) * C = (v0 - v₁) * D := by
              have : C * u0 ≤ C * u₁ := Nat.mul_le_mul_left C hle₁
              have : D * v₁ ≤ D * v0 := by omega
              have : v₁ ≤ v0 := Nat.le_of_mul_le_mul_left this hCD_pos.2
              zify [hle₁, this] at heq0 heq₁ ⊢; linarith
            exact hcop.symm.dvd_of_dvd_mul_right ⟨v0 - v₁, by linarith⟩
          have hdvd₂ : D ∣ (u₂ - u0) := by
            have hm : (u₂ - u0) * C = (v0 - v₂) * D := by
              have : C * u0 ≤ C * u₂ := Nat.mul_le_mul_left C hle₂
              have : D * v₂ ≤ D * v0 := by omega
              have : v₂ ≤ v0 := Nat.le_of_mul_le_mul_left this hCD_pos.2
              zify [hle₂, this] at heq0 heq₂ ⊢; linarith
            exact hcop.symm.dvd_of_dvd_mul_right ⟨v0 - v₂, by linarith⟩
          have h1 := Nat.mul_div_cancel' hdvd₁
          have h2 := Nat.mul_div_cancel' hdvd₂
          dsimp only at heq; rw [heq] at h1; omega
        have hmapT : Set.MapsTo (fun u => (u - u0) / D) (T : Set Nat) (Finset.range (2 * ECDSAAdd.p / M_den + 1) : Set Nat) := by
          intro u hu
          have hu' : u ∈ T := Finset.mem_coe.mp hu
          rw [Finset.mem_coe, Finset.mem_range]
          have hub := (Finset.mem_filter.mp hu').2.1
          have hmul : (u - u0) / D * M_den < 2 * ECDSAAdd.p := by
            have h1 : (u - u0) / D * (D0 * D') ≤ (u - u0) / D * D := Nat.mul_le_mul_left _ hD_ge
            have h2 : (u - u0) / D * D ≤ u - u0 := Nat.div_mul_le_self _ _
            have h3 : (u - u0) / D * (D0 * D') ≤ u := (h1.trans h2).trans (Nat.sub_le u u0)
            have h4 : (u - u0) / D * M_den = ((u - u0) / D * (D0 * D')) * (2 ^ k0 * C') := by dsimp [M_den]; ring
            rw [h4]
            exact (Nat.mul_le_mul_right (2 ^ k0 * C') h3).trans_lt hub
          exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hM_pos).mpr hmul.le)
        simpa only [Finset.card_range] using Finset.card_le_card_of_injOn (fun u => (u - u0) / D) hmapT hinjT
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    exact (Finset.card_le_card_of_injOn f (fun x hx => Finset.mem_coe.mpr (hmem x (Finset.mem_coe.mp hx))) hinj).trans hT_card
  have hcast : (S.card : ℝ) ≤ ((2 * ECDSAAdd.p / M_den : Nat) : ℝ) + 1 := by exact_mod_cast hcard_nat
  have hdiv : ((2 * ECDSAAdd.p / M_den : Nat) : ℝ) ≤ (2 * ECDSAAdd.p : ℝ) / (M_den : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := 2 * ECDSAAdd.p) (n := M_den))
  have hM_eq : (M_den : ℝ) = (2 : ℝ) ^ k0 * (D0 : ℝ) * (C' : ℝ) * (D' : ℝ) := by dsimp [M_den]; push_cast; ring
  rw [hM_eq] at hdiv; linarith

theorem backward_state_fiber_card (S : Finset Nat) (hS_sub : ∀ x ∈ S, 0 < x ∧ x < ECDSAAdd.p)
    (t u v : Nat) (hu : 0 < u) (hv : 0 < v) (hcop : u.Coprime v)
    (hreach : ∀ x ∈ S, SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p) = ⟨u, v⟩ ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1) :
    S.card ≤ 2 * (ECDSAAdd.p / (u * v) + 1) := by
  letI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  let T := (Finset.Ioo 0 ECDSAAdd.p).filter (fun D => ∃ C > 0, u * C + v * D = ECDSAAdd.p)
  let g : Nat → Nat × Bool := fun x =>
    let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
    let D := (runF (0, 1) γ).2
    let sgn := decide (((runF (1, 0) γ).1 : ℤ) * D - ((runF (1, 0) γ).2 : ℤ) * (runF (0, 1) γ).1 = (2 : ℤ) ^ t)
    (D, sgn)
  have hD_pres : ∀ (l : List StepKind) (C0 D0 : Nat), 0 < D0 → 0 < (runF (C0, D0) l).2 := by
    intro l; induction l with
    | nil => intro _ _ h0; exact h0
    | cons k l ih => intro C0 D0 h0; rw [runF_cons]; apply ih; cases k <;> dsimp [stepF] <;> omega
  have hmem : ∀ x ∈ S, g x ∈ T ×ˢ (Finset.univ : Finset Bool) := by
    intro x hx
    obtain ⟨hstate, hCpos⟩ := hreach x hx
    set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
    have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
      iter_alive_of_u_ne_zero _ hi.le (by rw [hstate]; exact Nat.ne_of_gt hu)
    have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
    rw [hstate] at hB
    have hdot := runF_runB_dot γ 0 1 u v
    rw [hB] at hdot; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
    have hDpos : 0 < (runF (0, 1) γ).2 := hD_pres γ 0 1 (by omega)
    have hDlt : (runF (0, 1) γ).2 < ECDSAAdd.p := by
      have h1 : 1 ≤ (runF (0, 1) γ).1 * u := Nat.mul_pos hCpos hu
      have h2 : (runF (0, 1) γ).2 ≤ (runF (0, 1) γ).2 * v := Nat.le_mul_of_pos_right _ hv
      linarith
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hDpos, hDlt⟩,
      (runF (0, 1) γ).1, hCpos, by linarith⟩, Finset.mem_univ _⟩
  have hinj : Set.InjOn g (S : Set Nat) := by
    intro x₁ hx₁ x₂ hx₂ hgeq
    obtain ⟨_, hx₁p⟩ := hS_sub x₁ hx₁
    obtain ⟨_, hx₂p⟩ := hS_sub x₂ hx₂
    have hcong : ∀ x ∈ S,
        let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
        (((runF (0, 1) γ).2 : ECDSAAdd.Fp) * (x : ECDSAAdd.Fp) =
          (if (g x).2 then (1 : ECDSAAdd.Fp) else -1) * ((2 : ECDSAAdd.Fp) ^ t * (u : ECDSAAdd.Fp))) ∧
        ((runF (0, 1) γ).2 : ECDSAAdd.Fp) ≠ 0 := by
      intro x hx
      obtain ⟨hstate, _⟩ := hreach x hx
      set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
      have hlen : γ.length = t := traceKinds_length _ _
      have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
        iter_alive_of_u_ne_zero _ hi.le (by rw [hstate]; exact Nat.ne_of_gt hu)
      have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
      rw [hstate] at hB
      have hdotC := runF_runB_dot γ 0 1 u v
      have hdotA := runF_runB_dot γ 1 0 u v
      rw [hB] at hdotC hdotA
      simp only [SkywalkNat.init, zero_mul, one_mul, zero_add, add_zero] at hdotC hdotA
      obtain ⟨sgn, hdet⟩ := runF_det_abs γ 1 0 0 1
      rw [hlen] at hdet; simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, sub_zero] at hdet
      have hsgn_eq : (g x).2 = sgn := by
        dsimp only [g]
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hdet
          rw [hdet, decide_eq_false_iff_not]
          have h2pos : (0 : ℤ) < (2 : ℤ) ^ t := by positivity
          omega
        · simp only [↓reduceIte, one_mul] at hdet; rw [hdet]; simp
      have helim : ((runF (0, 1) γ).2 : ℤ) * x - ((runF (1, 0) γ).2 : ℤ) * ECDSAAdd.p =
          (if sgn then (1 : ℤ) else -1) * (2 : ℤ) ^ t * u := by
        have h1 : ((runF (1, 0) γ).1 : ℤ) * u + ((runF (1, 0) γ).2 : ℤ) * v = x := by exact_mod_cast hdotA
        have h2 : ((runF (0, 1) γ).1 : ℤ) * u + ((runF (0, 1) γ).2 : ℤ) * v = ECDSAAdd.p := by exact_mod_cast hdotC
        calc ((runF (0, 1) γ).2 : ℤ) * x - ((runF (1, 0) γ).2 : ℤ) * ECDSAAdd.p
            = ((runF (0, 1) γ).2 : ℤ) * (((runF (1, 0) γ).1 : ℤ) * u + ((runF (1, 0) γ).2 : ℤ) * v) -
              ((runF (1, 0) γ).2 : ℤ) * (((runF (0, 1) γ).1 : ℤ) * u + ((runF (0, 1) γ).2 : ℤ) * v) := by rw [h1, h2]
          _ = (((runF (1, 0) γ).1 : ℤ) * (runF (0, 1) γ).2 - ((runF (1, 0) γ).2 : ℤ) * (runF (0, 1) γ).1) * u := by ring
          _ = (if sgn then (1 : ℤ) else -1) * (2 : ℤ) ^ t * u := by rw [hdet]
      have hcast := congrArg (Int.cast (R := ECDSAAdd.Fp)) helim
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
        ZMod.natCast_self, mul_zero, sub_zero] at hcast
      have hif : (Int.cast (if sgn then (1 : ℤ) else -1) : ECDSAAdd.Fp) = (if (g x).2 then (1 : ECDSAAdd.Fp) else -1) := by
        rw [hsgn_eq]; cases sgn <;> simp
      rw [hif, mul_assoc] at hcast
      have hD_mem := (Finset.mem_filter.mp (Finset.mem_product.mp (hmem x hx)).1).1
      obtain ⟨hDpos, hDlt⟩ := Finset.mem_Ioo.mp hD_mem
      have hDne : ((runF (0, 1) γ).2 : ECDSAAdd.Fp) ≠ 0 := by
        intro hz
        exact (Nat.not_le_of_lt hDlt) (Nat.le_of_dvd hDpos ((ZMod.natCast_eq_zero_iff _ _).mp hz))
      exact ⟨hcast, hDne⟩
    obtain ⟨hc1, hne1⟩ := hcong x₁ (Finset.mem_coe.mp hx₁)
    obtain ⟨hc2, _⟩ := hcong x₂ (Finset.mem_coe.mp hx₂)
    have hD_eq : (runF (0, 1) (traceKinds (SkywalkNat.init x₁ ECDSAAdd.p) t)).2 =
        (runF (0, 1) (traceKinds (SkywalkNat.init x₂ ECDSAAdd.p) t)).2 := congrArg Prod.fst hgeq
    have hs_eq : (g x₁).2 = (g x₂).2 := congrArg Prod.snd hgeq
    rw [← hD_eq, ← hs_eq] at hc2
    have hx_fp : (x₁ : ECDSAAdd.Fp) = (x₂ : ECDSAAdd.Fp) := mul_left_cancel₀ hne1 (hc1.trans hc2.symm)
    have hv1 : (x₁ : ECDSAAdd.Fp).val = x₁ := ZMod.val_natCast_of_lt hx₁p
    have hv2 : (x₂ : ECDSAAdd.Fp).val = x₂ := ZMod.val_natCast_of_lt hx₂p
    rw [← hv1, ← hv2, hx_fp]
  have hc := Finset.card_le_card_of_injOn g (fun x hx => Finset.mem_coe.mpr (hmem x (Finset.mem_coe.mp hx))) hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at hc
  exact hc.trans (Nat.mul_le_mul_left 2 (linear_diophantine_card u v ECDSAAdd.p hu hv hcop))

theorem leading_E_steps (x k0 : Nat) (hdiv : 2 ^ k0 ∣ x) (hodd : (x / 2 ^ k0) % 2 = 1)
    (hxp : x < ECDSAAdd.p) :
    SkywalkNat.step^[k0] (SkywalkNat.init x ECDSAAdd.p) = ⟨x / 2 ^ k0, ECDSAAdd.p⟩ ∧
    SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨(ECDSAAdd.p - x / 2 ^ k0) / 2, x / 2 ^ k0⟩ ∧
    traceKinds (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) = List.replicate k0 .E ++ [.O1] ∧
    runF (0, 1) (List.replicate k0 .E ++ [.O1]) = (2, 1) := by
  have hx_pos : 0 < x := by
    by_contra h0; have hx0 : x = 0 := by omega
    rw [hx0] at hodd; simp at hodd
  have hk0_step : ∀ j ≤ k0, SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p) = ⟨x / 2 ^ j, ECDSAAdd.p⟩ ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) j = List.replicate j .E := by
    intro j hj
    induction j with
    | zero => simp [SkywalkNat.init, traceKinds]
    | succ j ih =>
      obtain ⟨hst, htr⟩ := ih (by omega)
      have h2j : 2 ^ (j + 1) ∣ x := dvd_trans (Nat.pow_dvd_pow 2 hj) hdiv
      have hdivj : (x / 2 ^ j) % 2 = 0 := by
        obtain ⟨q, rfl⟩ := h2j; rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]; omega
      have hne : x / 2 ^ j ≠ 0 := by
        obtain ⟨q, hq⟩ := h2j
        have hq0 : 0 < q := by
          by_contra h
          have hqz : q = 0 := by omega
          rw [hqz] at hq; simp at hq; omega
        rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]; omega
      have hstep : SkywalkNat.step ⟨x / 2 ^ j, ECDSAAdd.p⟩ = ⟨x / 2 ^ (j + 1), ECDSAAdd.p⟩ := by
        unfold SkywalkNat.step; rw [if_neg hne, if_pos hdivj, Nat.div_div_eq_div_mul, ← pow_succ]
      have hkd : stepKind ⟨x / 2 ^ j, ECDSAAdd.p⟩ = .E := by unfold stepKind; rw [if_pos hdivj]
      refine ⟨by rw [Function.iterate_succ_apply', hst, hstep], ?_⟩
      rw [traceKinds_add _ j 1, htr, hst]; simp only [traceKinds, hkd, List.replicate_succ']
  obtain ⟨hst_k, htr_k⟩ := hk0_step k0 (le_refl k0)
  have hlt_p : x / 2 ^ k0 < ECDSAAdd.p := (Nat.div_le_self x _).trans_lt hxp
  have hne_k : x / 2 ^ k0 ≠ 0 := by omega
  have hnot_even : (x / 2 ^ k0) % 2 ≠ 0 := by omega
  have hnot_le : ¬ ECDSAAdd.p ≤ x / 2 ^ k0 := by omega
  have hstep_o1 : SkywalkNat.step ⟨x / 2 ^ k0, ECDSAAdd.p⟩ = ⟨(ECDSAAdd.p - x / 2 ^ k0) / 2, x / 2 ^ k0⟩ := by
    unfold SkywalkNat.step; rw [if_neg hne_k, if_neg hnot_even, if_neg hnot_le]
  have hkd_o1 : stepKind ⟨x / 2 ^ k0, ECDSAAdd.p⟩ = .O1 := by
    unfold stepKind; rw [if_neg hnot_even, if_neg hnot_le]
  have hrunF_rep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
    intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
  refine ⟨hst_k, by rw [Function.iterate_succ_apply', hst_k, hstep_o1],
    by rw [traceKinds_add _ k0 1, htr_k, hst_k]; simp [traceKinds, hkd_o1],
    by rw [runF_append, hrunF_rep k0]; rfl⟩

theorem forced_eo0_step (x k0 : Nat) (hk0 : 1 ≤ k0) (hdiv : 2 ^ k0 ∣ x)
    (hodd : (x / 2 ^ k0) % 2 = 1) (hxp : x < ECDSAAdd.p) (j : Nat) (hj : j ≤ k0 - 1) :
    let zj := SkywalkNat.step^[j] (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p))
    let γj := traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) j
    (∀ k ∈ γj, k ∈ eo0Kinds) ∧
    zj.v = x / 2 ^ k0 ∧
    (runF (2, 1) γj).1 = 2 ^ (j + 1) ∧
    (runF (2, 1) γj).2 < 2 ^ (j + 1) ∧
    2 ^ (j + 1) * zj.u + (runF (2, 1) γj).2 * (x / 2 ^ k0) = ECDSAAdd.p := by
  obtain ⟨_, hz1_eq, _, _⟩ := leading_E_steps x k0 hdiv hodd hxp
  set v0 := x / 2 ^ k0
  have hv0_lt : 2 ^ k0 * v0 < ECDSAAdd.p := by have : 2 ^ k0 * v0 = x := Nat.mul_div_cancel' hdiv; omega
  have hv0_pos : 0 < v0 := Nat.pos_of_ne_zero (fun h0 => by have : v0 % 2 = 1 := hodd; rw [h0] at this; simp at this)
  induction j with
  | zero =>
    refine ⟨fun _ h => by simp [traceKinds] at h, by simp [hz1_eq], by simp [traceKinds, runF], by simp [traceKinds, runF], ?_⟩
    simp only [Function.iterate_zero_apply, hz1_eq, traceKinds, runF, List.foldl_nil, Nat.zero_add, pow_one, one_mul]
    have hpo := p_odd
    have hltp : v0 < ECDSAAdd.p := (Nat.div_le_self x _).trans_lt hxp
    have hv0_odd : v0 % 2 = 1 := hodd
    omega
  | succ j ih =>
    obtain ⟨hEO, hvj, hCj, hDj, hlin⟩ := ih (by omega)
    set zj := SkywalkNat.step^[j] (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p))
    set γj := traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) j
    have hgt : v0 < zj.u := by
      have hpow_le : 2 ^ (j + 2) ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by omega)
      have hsum_lt : (2 ^ (j + 1) + (runF (2, 1) γj).2) * v0 < ECDSAAdd.p := by
        have h1 : 2 ^ (j + 1) + (runF (2, 1) γj).2 ≤ 2 ^ (j + 2) := by
          rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]; omega
        linarith [Nat.mul_le_mul_right v0 (h1.trans hpow_le)]
      nlinarith
    have hkd_in : stepKind zj ∈ eo0Kinds := by
      unfold stepKind eo0Kinds; split_ifs with he hle
      · simp
      · simp
      · exfalso; rw [hvj] at hle; omega
    have htr_succ : traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (j + 1) = γj ++ [stepKind zj] := by
      rw [traceKinds_add _ j 1]; rfl
    have hstep_v : (SkywalkNat.step zj).v = v0 := by
      unfold SkywalkNat.step; rw [if_neg (by omega)]
      split_ifs with he hle
      · exact hvj
      · exact hvj
      · exfalso; rw [hvj] at hle; omega
    have hB_one := stepB_step zj (by omega) (by rw [hvj]; exact hodd)
    have hdot_one := stepF_dot (stepKind zj) (runF (2, 1) γj).1 (runF (2, 1) γj).2 (SkywalkNat.step zj).u (SkywalkNat.step zj).v
    rw [hB_one, hvj] at hdot_one
    have hF_succ : runF (2, 1) (γj ++ [stepKind zj]) = stepF (stepKind zj) (runF (2, 1) γj) := by rw [runF_append]; rfl
    have hC_succ : (stepF (stepKind zj) (runF (2, 1) γj)).1 = 2 ^ (j + 2) := by
      simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hkd_in
      rcases hkd_in with hk | hk <;> rw [hk] <;> simp [stepF, hCj, pow_succ']
    have hD_succ : (stepF (stepKind zj) (runF (2, 1) γj)).2 < 2 ^ (j + 2) := by
      simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hkd_in
      rcases hkd_in with hk | hk <;> rw [hk] <;> simp [stepF, hCj, pow_succ'] <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [htr_succ]; intro k hk; rcases List.mem_append.mp hk with h1 | h2
      · exact hEO k h1
      · simp at h2; rw [h2]; exact hkd_in
    · rw [Function.iterate_succ_apply']; exact hstep_v
    · rw [htr_succ, hF_succ]; exact hC_succ
    · rw [htr_succ, hF_succ]; exact hD_succ
    · rw [htr_succ, hF_succ, Function.iterate_succ_apply', ← hstep_v]
      have hlin' : (runF (2, 1) γj).1 * zj.u + (runF (2, 1) γj).2 * v0 = ECDSAAdd.p := by rw [hCj]; exact hlin
      rw [show j + 1 + 1 = j + 2 from rfl, ← hC_succ, hdot_one, hlin']

theorem forced_eo0_phase (x k0 : Nat) (hk0 : 1 ≤ k0) (hdiv : 2 ^ k0 ∣ x)
    (hodd : (x / 2 ^ k0) % 2 = 1) (hxp : x < ECDSAAdd.p) :
    let z1 := SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)
    let γ1 := traceKinds z1 (k0 - 1)
    let z2 := SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)
    let D0 := (runF (2, 1) γ1).2
    (∀ k ∈ γ1, k ∈ eo0Kinds) ∧
    (runF (2, 1) γ1).1 = 2 ^ k0 ∧ D0 < 2 ^ k0 ∧
    (z2.u + z2.v) * 2 ^ k0 < 2 * ECDSAAdd.p ∧
    ((z2.u : ℝ) + (z2.v : ℝ)) ≤ (2 - (D0 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 := by
  have h := forced_eo0_step x k0 hk0 hdiv hodd hxp (k0 - 1) (le_refl _)
  have h2k : (k0 - 1) + (k0 + 1) = 2 * k0 := by omega
  have hsub1 : (k0 - 1) + 1 = k0 := by omega
  rw [← Function.iterate_add_apply, h2k, hsub1] at h
  obtain ⟨hEO, hv2, hC2, hD2, hlin⟩ := h
  set v0 := x / 2 ^ k0
  set D0 := (runF (2, 1) (traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1))).2
  have hv0_lt : 2 ^ k0 * v0 < ECDSAAdd.p := by have : 2 ^ k0 * v0 = x := Nat.mul_div_cancel' hdiv; omega
  have hnat_lt : ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
      (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0 < 2 * ECDSAAdd.p := by
    rw [hv2]; nlinarith
  have hreal_le : ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤
      (2 - (D0 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 := by
    rw [hv2]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k0 := by positivity
    have hlinR : (2 : ℝ) ^ k0 * ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        (D0 : ℝ) * (v0 : ℝ) = (ECDSAAdd.p : ℝ) := by exact_mod_cast hlin
    have hv0R : (2 : ℝ) ^ k0 * (v0 : ℝ) ≤ (ECDSAAdd.p : ℝ) := by exact_mod_cast hv0_lt.le
    have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
    have hD0_le : (D0 : ℝ) ≤ (2 : ℝ) ^ k0 := by exact_mod_cast hD2.le
    have h2k_mul : (2 : ℝ) ^ k0 * (((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) + (v0 : ℝ)) ≤
        (2 - (D0 : ℝ) / (2 : ℝ) ^ k0) * (ECDSAAdd.p : ℝ) := by
      have h1 : (2 : ℝ) ^ k0 * (((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) + (v0 : ℝ)) =
          (ECDSAAdd.p : ℝ) + ((2 : ℝ) ^ k0 - (D0 : ℝ)) * (v0 : ℝ) := by linarith
      have h2 : ((2 : ℝ) ^ k0 - (D0 : ℝ)) * (v0 : ℝ) ≤ ((2 : ℝ) ^ k0 - (D0 : ℝ)) * ((ECDSAAdd.p : ℝ) / (2 : ℝ) ^ k0) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact (le_div_iff₀ h2k_pos).mpr (by linarith)
      have h3 : (ECDSAAdd.p : ℝ) + ((2 : ℝ) ^ k0 - (D0 : ℝ)) * ((ECDSAAdd.p : ℝ) / (2 : ℝ) ^ k0) =
          (2 - (D0 : ℝ) / (2 : ℝ) ^ k0) * (ECDSAAdd.p : ℝ) := by field_simp [h2k_pos.ne']; ring
      linarith
    have hcoeff_nn : 0 ≤ 2 - (D0 : ℝ) / (2 : ℝ) ^ k0 := by
      have : (D0 : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one h2k_pos).mpr hD0_le; linarith
    have h4 := h2k_mul.trans (mul_le_mul_of_nonneg_left hpR hcoeff_nn)
    exact (le_div_iff₀ h2k_pos).mpr (by linarith)
  exact ⟨hEO, hC2, hD2, hnat_lt, hreal_le⟩

/-! ### 7. Unified `BadS_k0` bounds (`k0 = 0`, `k0 = 1` reduction, Option 1 Way A/B, Option 2) -/

def BadS (S : Nat) : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u ≠ 0)

def BadS_k0 (S k0 : Nat) : Finset Nat :=
  (BadS S).filter (fun x => 2 ^ k0 ∣ x ∧ (x / 2 ^ k0) % 2 = 1)

theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : Nat) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  have h1 : (1 - r) * ∑ j ∈ Finset.range N, r ^ j = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h2 : (1 - r) * ∑ j ∈ Finset.range N, r ^ j ≤ 1 := by rw [h1]; linarith [pow_nonneg hr0 N]
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

theorem case3_card_bound_gen (B : BackSpec) (S_step : Nat) (hS_le : S_step ≤ 512)
    (S : Finset Nat) (hS_sub : S ⊆ BadS S_step) (t : Nat) (ht : t ≤ S_step)
    (T0 cfac : ℝ) (hT0 : 0 < T0) (hcfac : 0 < cfac)
    (hC_pos : ∀ x ∈ S, 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1)
    (huv_fac : ∀ x ∈ S,
      let u := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
      let v := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      2 * ((ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ)) + 1) ≤ cfac * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)))
    (hPsiB : ∀ x ∈ S, ∀ L, S_step + 1 ≤ L → L ≤ 512 →
      SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ →
      T0 * B.qL ^ (L - (S_step + 1)) <
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
               ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) :
    (S.card : ℝ) ≤ ((2 : ℝ) ^ 256 / T0) *
      (cfac * B.psiB 1 1 * B.rhoB ^ (S_step - t) / (1 - B.rhoB / B.qL)) := by
  let SL : Nat → Finset Nat := fun j =>
    S.filter (fun x => SkywalkNat.step^[S_step + j] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩)
  have hcov : S ⊆ (Finset.range (512 - S_step)).biUnion SL := by
    intro x hx
    have hbad := Finset.mem_filter.mp (hS_sub hx)
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    obtain ⟨L, hL1, hL2, hterm, _⟩ := exists_term_time S_step hS_le hx0 hxp hbad.2
    refine Finset.mem_biUnion.mpr ⟨L - (S_step + 1), Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    rwa [show S_step + (L - (S_step + 1)) = L - 1 by omega]
  have hcard_sum : (S.card : ℝ) ≤ ∑ j ∈ Finset.range (512 - S_step), ((SL j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hper_j : ∀ j ∈ Finset.range (512 - S_step),
      ((SL j).card : ℝ) ≤ ((2 : ℝ) ^ 256 / T0) *
        (cfac * B.psiB 1 1 * B.rhoB ^ (S_step - t) * (B.rhoB / B.qL) ^ j) := by
    intro j hj
    have hjlt : j < 512 - S_step := Finset.mem_range.mp hj
    set Lb := (S_step - t) + j
    let fB : Nat → List StepKind := fun x =>
      (traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb).reverse
    have hfib := card_le_list_sum_fiber (SL j) (pathsOf allKinds Lb) fB
      (fun x _ => mem_pathsOf_all (by simp [fB, traceKinds_length]))
    have hper_γ : ∀ γ ∈ pathsOf allKinds Lb,
        (((SL j).filter (fun x => fB x = γ)).card : ℝ) ≤
          (cfac * (2 : ℝ) ^ 256 / (T0 * B.qL ^ j)) *
            B.psiB ((runBL (1, 1) γ).1 : ℝ) ((runBL (1, 1) γ).2 : ℝ) := by
      intro γ _
      set F := (SL j).filter (fun x => fB x = γ)
      have huv_pos := runBL_pos γ (by omega : 0 < 1) (by omega : 0 < 1)
      have huR : (0 : ℝ) < ((runBL (1, 1) γ).1 : ℝ) := by exact_mod_cast huv_pos.1
      have hvR : (0 : ℝ) < ((runBL (1, 1) γ).2 : ℝ) := by exact_mod_cast huv_pos.2
      by_cases hFne : F.Nonempty
      · obtain ⟨x0, hx0F⟩ := hFne
        have hx0SL : x0 ∈ SL j := (Finset.mem_filter.mp hx0F).1
        have hx0S : x0 ∈ S := (Finset.mem_filter.mp hx0SL).1
        obtain ⟨hx0_0, hx0_p⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp (hS_sub hx0S)).1
        set uv := runBL (1, 1) γ
        have hstate_all : ∀ x ∈ F, SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p) = ⟨uv.1, uv.2⟩ := by
          intro x hxF
          have hxSL := (Finset.mem_filter.mp hxF).1
          have hfx : fB x = γ := (Finset.mem_filter.mp hxF).2
          have hterm := (Finset.mem_filter.mp hxSL).2
          have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
          have halive : ∀ i < Lb, 0 < (SkywalkNat.step^[i] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u := by
            intro i hi; rw [← Function.iterate_add_apply]
            exact iter_alive_of_u_ne_zero _ (show i + t ≤ S_step + j by omega) (by rw [hterm]; decide)
          have hB := runB_traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb hval.1 hval.2.1 halive
          rw [← Function.iterate_add_apply, show Lb + t = S_step + j by omega, hterm] at hB
          have hrev : runB (1, 1) (traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb) = uv := by
            dsimp only [uv]; rw [← hfx]; exact (runBL_reverse (1, 1) _).symm
          rw [hrev] at hB
          exact SkywalkNat.State.ext (congrArg Prod.fst hB).symm (congrArg Prod.snd hB).symm
        have hcop_uv : uv.1.Coprime uv.2 := by
          have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
          have hg0 := hval0.2.2.trans (canonical_coprime_p hx0_0 hx0_p)
          rw [hstate_all x0 hx0F] at hg0; exact hg0
        have hcardF := backward_state_fiber_card F
          (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (hS_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1)
          t uv.1 uv.2 huv_pos.1 huv_pos.2 hcop_uv
          (fun x hx => ⟨hstate_all x hx, hC_pos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1⟩)
        have hfac0 := huv_fac x0 hx0S
        rw [hstate_all x0 hx0F] at hfac0
        have hcardF_real : (F.card : ℝ) ≤ cfac * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ)) := by
          have hcR : (F.card : ℝ) ≤ ((2 * (ECDSAAdd.p / (uv.1 * uv.2) + 1) : Nat) : ℝ) := by exact_mod_cast hcardF
          have hdiv : ((ECDSAAdd.p / (uv.1 * uv.2) : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) / ((uv.1 : ℝ) * (uv.2 : ℝ)) := by
            simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := uv.1 * uv.2))
          have hcR2 : (F.card : ℝ) ≤ 2 * ((ECDSAAdd.p : ℝ) / ((uv.1 : ℝ) * (uv.2 : ℝ)) + 1) := by
            push_cast at hcR; linarith
          exact hcR2.trans hfac0
        have hpsi_gt : T0 * B.qL ^ j < (uv.1 : ℝ) * (uv.2 : ℝ) * B.psiB (uv.1 : ℝ) (uv.2 : ℝ) := by
          have h1 := hPsiB x0 hx0S (S_step + 1 + j) (by omega) (by omega) (by
            simpa only [show S_step + 1 + j - 1 = S_step + j by omega] using (Finset.mem_filter.mp hx0SL).2)
          rw [hstate_all x0 hx0F, show S_step + 1 + j - (S_step + 1) = j by omega] at h1; exact h1
        have hqpos : 0 < T0 * B.qL ^ j := mul_pos hT0 (pow_pos B.hqL_pos j)
        have h1le : 1 / ((uv.1 : ℝ) * (uv.2 : ℝ)) ≤ B.psiB (uv.1 : ℝ) (uv.2 : ℝ) / (T0 * B.qL ^ j) := by
          rw [div_le_div_iff₀ (by positivity) hqpos]; linarith
        refine hcardF_real.trans ?_
        calc cfac * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ))
            = (cfac * (2 : ℝ) ^ 256) * (1 / ((uv.1 : ℝ) * (uv.2 : ℝ))) := by ring
          _ ≤ (cfac * (2 : ℝ) ^ 256) * (B.psiB (uv.1 : ℝ) (uv.2 : ℝ) / (T0 * B.qL ^ j)) :=
              mul_le_mul_of_nonneg_left h1le (by positivity)
          _ = (cfac * (2 : ℝ) ^ 256 / (T0 * B.qL ^ j)) * B.psiB (uv.1 : ℝ) (uv.2 : ℝ) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty, Nat.cast_zero]
        have h1 := B.hpsi_pos _ _ huR hvR
        have hq := B.hqL_pos; positivity
    have hsum1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
    rw [list_sum_mul_left] at hsum1
    have htree := sum_pathsAll_B B.psiB B.rhoB B.hrhoB_nn B.hpsi_contract Lb 1 1 (by omega) (by omega)
    have hq := B.hqL_pos
    have hsum2 := hsum1.trans (mul_le_mul_of_nonneg_left htree (by positivity))
    refine hsum2.trans_eq ?_
    dsimp only [Lb]; rw [pow_add B.rhoB]; simp only [Nat.cast_one, div_pow]
    field_simp [hT0.ne', hq.ne']
  have hsum_all := hcard_sum.trans (Finset.sum_le_sum hper_j)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  have hg := geom_sum_le_inv (div_nonneg B.hrhoB_nn B.hqL_pos.le) ((div_lt_one B.hqL_pos).mpr B.hrhoB_lt_qL) (512 - S_step)
  have hpsi11 : 0 ≤ B.psiB 1 1 := (B.hpsi_pos 1 1 (by norm_num) (by norm_num)).le
  have hrp : 0 ≤ B.rhoB ^ (S_step - t) := pow_nonneg B.hrhoB_nn _
  have hcomb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ cfac * B.psiB 1 1 * B.rhoB ^ (S_step - t))) (by positivity : 0 ≤ (2 : ℝ) ^ 256 / T0)
  exact (hsum_all.trans hcomb).trans_eq (by ring)

theorem badS_k0_zero_gen (F1 : FwdSpec) (B2 : BackSpec) (S_step m e : Nat)
    (hS_le : S_step ≤ 512) (hm : 1 + m ≤ S_step) :
    ((BadS_k0 S_step 0).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (2 : ℝ) ^ (128 * (F1.a - 2)) * F1.phi 2 1 * F1.rho ^ m +
      (1 / B2.K) * (2 : ℝ) ^ (256 * (B2.fwd.a - 1)) * B2.fwd.phi 2 1 * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e +
      (5 / 2 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (1 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
  set S0 := BadS_k0 S_step 0
  set t : Nat := 1 + m
  set T0 : ℝ := 1 / (2 : ℝ) ^ e
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  let c1Pred : Nat → Prop := fun x =>
    let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
    (runF (0, 1) γ).1 * (runF (0, 1) γ).2 ≤ ECDSAAdd.p
  let c3Pred : Nat → Prop := fun x =>
    ∀ L, S_step + 1 ≤ L → L ≤ 512 →
      SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ →
      T0 * B2.qL ^ (L - (S_step + 1)) <
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)
  set S1 := S0.filter c1Pred
  set S2 := S0.filter (fun x => ¬ c1Pred x ∧ ¬ c3Pred x)
  set S3 := S0.filter (fun x => ¬ c1Pred x ∧ c3Pred x)
  have hsplit : (S0.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    have hsub : S0 ⊆ S1 ∪ (S2 ∪ S3) := by
      intro x hx
      by_cases h1 : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · by_cases h3 : c3Pred x
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le S2 S3
    have hnat : S0.card ≤ S1.card + S2.card + S3.card := by omega
    exact_mod_cast hnat
  have hx_facts : ∀ x ∈ S0,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) t = .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) hmem.2.2 hxp
    have hu_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u := iter_alive_of_u_ne_zero _ hm hbad.2
    have htr_t : traceKinds (SkywalkNat.init x ECDSAAdd.p) t = .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m := by
      simpa only [htr1, List.replicate_zero, List.nil_append, List.cons_append] using traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 m
    have hCpos : 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 := by
      rw [htr_t, runF_cons]; exact (runF_pos _ (by omega : 0 < 2) (by omega : 0 < 1)).1
    exact ⟨hx0, hxp, hu_t, htr_t, hCpos⟩
  -- S1
  have hS1 : (S1.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ (128 * (F1.a - 2)) * F1.phi 2 1 * F1.rho ^ m) := by
    let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
    have hfib := card_le_list_sum_fiber S1 (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    have hper : ∀ γ ∈ pathsOf allKinds m,
        ((S1.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (2 : ℝ) ^ 256 * (2 : ℝ) ^ (128 * (F1.a - 2)) * F1.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
      intro γ _
      set F := S1.filter (fun x => f1 x = γ)
      have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
      have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
      have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0_S1 := (Finset.mem_filter.mp hx0).1
        have hx0_S0 := (Finset.mem_filter.mp hx0_S1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0_S1).2
        have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
        dsimp only [f1] at hfx0
        have htr0 := (hx_facts x0 hx0_S0).2.2.2.1; rw [hfx0] at htr0
        have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
        have hCD_le : (runF (2, 1) γ).1 * (runF (2, 1) γ).2 ≤ ECDSAAdd.p := by
          dsimp only [c1Pred] at hc1_0; rwa [htr0, hF_eq] at hc1_0
        have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        have hcF := forward_prefix_fiber_card F
          (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; ⟨hf.1, hf.2.1⟩)
          t (.O1 :: γ)
          (fun x hx => by
            have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2; dsimp only [f1] at hfx
            have hf := hx_facts x hxS0; exact ⟨by rw [hf.2.2.2.1, hfx], hf.2.2.1⟩)
          hpos.1 hpos.2 hcop
        rw [hF_eq] at hcF
        have hdiv : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) + 1 : Nat) : ℝ) ≤
            2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
          have h1 : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) : Nat) : ℝ) ≤
              (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
            simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := (runF (2, 1) γ).1 * (runF (2, 1) γ).2))
          have h2 : (1 : ℝ) ≤ (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
            (one_le_div (by positivity)).mpr (by exact_mod_cast hCD_le)
          have h3 : (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) ≤
              (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
          push_cast; linarith [show (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) +
              (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) =
              2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) by ring]
        have hsqM : ((2 : ℝ) ^ 256) ^ (F1.a - 2) ≤ ((2 : ℝ) ^ (128 * (F1.a - 2))) ^ 2 := by
          rw [← pow_mul, ← pow_mul]; apply le_of_eq; congr 1; omega
        have hinv := F1.hinv _ _ ((2 : ℝ) ^ 256) ((2 : ℝ) ^ (128 * (F1.a - 2))) hC_R hD_R (by positivity) (by positivity)
          (by exact_mod_cast hCD_le.trans p_lt_256.le) hsqM
        have hcardR : (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
          (Nat.cast_le.mpr hcF).trans hdiv
        calc (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 * (1 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by linarith [show 2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) = 2 * (2 : ℝ) ^ 256 * (1 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) by ring]
          _ ≤ 2 * (2 : ℝ) ^ 256 * (((2 : ℝ) ^ (128 * (F1.a - 2)) / 2) * F1.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (128 * (F1.a - 2)) * F1.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := F1.hpos _ _ hC_R hD_R; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (sum_pathsAll_F F1.phi F1.rho F1.hrho_nn F1.hcontract m 2 1 (by omega) (by omega)) (by positivity))
    refine h2.trans_eq ?_; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
  -- S2
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((1 / B2.K) * (2 : ℝ) ^ (256 * (B2.fwd.a - 1)) * B2.fwd.phi 2 1 * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e) := by
    let SL2 : Nat → Finset Nat := fun j =>
      S2.filter (fun x => SkywalkNat.step^[S_step + j] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ ∧
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤ T0 * B2.qL ^ j)
    have hcov2 : S2 ⊆ (Finset.range (512 - S_step)).biUnion SL2 := by
      intro x hx
      have hnc3 : ¬ c3Pred x := (Finset.mem_filter.mp hx).2.2
      dsimp only [c3Pred] at hnc3; push_neg at hnc3
      obtain ⟨L, hL1, hL2, hterm, hle⟩ := hnc3
      exact Finset.mem_biUnion.mpr ⟨L - (S_step + 1), Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hx, by rwa [show S_step + (L - (S_step + 1)) = L - 1 by omega], hle⟩⟩
    have hsum2 : (S2.card : ℝ) ≤ ∑ j ∈ Finset.range (512 - S_step), ((SL2 j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    have hper_j : ∀ j ∈ Finset.range (512 - S_step),
        ((SL2 j).card : ℝ) ≤ (1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a * (T0 * B2.qL ^ j) * (B2.fwd.phi 2 1 * B2.fwd.rho ^ m) := by
      intro j _
      let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
      have hfib := card_le_list_sum_fiber (SL2 j) (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
      have hper_γ : ∀ γ ∈ pathsOf allKinds m,
          (((SL2 j).filter (fun x => f1 x = γ)).card : ℝ) ≤
            (1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a * (T0 * B2.qL ^ j) * B2.fwd.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
        intro γ _
        set F := (SL2 j).filter (fun x => f1 x = γ)
        have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
        have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
        have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0_SL2 := (Finset.mem_filter.mp hx0).1
          have hx0_S2 := (Finset.mem_filter.mp hx0_SL2).1
          have hx0_S0 := (Finset.mem_filter.mp hx0_S2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0_S2).2.1
          have hpsi_le := (Finset.mem_filter.mp hx0_SL2).2.2
          have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2; dsimp only [f1] at hfx0
          have hf0 := hx_facts x0 hx0_S0
          have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t = .O1 :: γ := by rw [hf0.2.2.2.1, hfx0]
          have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
          have hCD_gt : ECDSAAdd.p < (runF (2, 1) γ).1 * (runF (2, 1) γ).2 := by
            dsimp only [c1Pred] at hnc1; rw [htr0, hF_eq] at hnc1; omega
          have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
          have hcF := forward_prefix_fiber_card F
            (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1; ⟨hf.1, hf.2.1⟩)
            t (.O1 :: γ)
            (fun x hx => by
              have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
              have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2; dsimp only [f1] at hfx
              have hf := hx_facts x hxS0; exact ⟨by rw [hf.2.2.2.1, hfx], hf.2.2.1⟩)
            hpos.1 hpos.2 hcop
          rw [hF_eq, Nat.div_eq_of_lt hCD_gt] at hcF
          have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
          have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t p_pos p_odd
            (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hf0.2.2.1))
          rw [htr0] at hB0
          have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
            (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
          rw [hB0, hF_eq] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
          have hcoup := B2.hcoup _ _ _ _ hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.1) (Nat.cast_pos.mpr hval0.1)
          have hlinR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
              ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
            exact_mod_cast hdot0.le.trans p_lt_256.le
          have hpowa := pow_le_pow_left₀ (by positivity) hlinR B2.fwd.a
          have hphiF_pos := B2.fwd.hpos _ _ hC_R hD_R
          have hqpos := B2.hqL_pos
          have h1 : B2.K ≤ B2.fwd.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 * (T0 * B2.qL ^ j) * ((2 : ℝ) ^ 256) ^ B2.fwd.a :=
            hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_le hphiF_pos.le) hpowa (by positivity) (by positivity))
          have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
          have hKpos := B2.hK_pos
          have h2 : (1 : ℝ) ≤ (1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a * (T0 * B2.qL ^ j) * B2.fwd.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
            have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / B2.K)
            rw [one_div_mul_cancel hKpos.ne'] at hm
            exact hm.trans_eq (by ring)
          exact hcard1.trans h2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          have := B2.fwd.hpos _ _ hC_R hD_R; have := B2.hK_pos; have := B2.hqL_pos; positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
      rw [list_sum_mul_left] at h1
      have := B2.hK_pos; have := B2.hqL_pos
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using sum_pathsAll_F B2.fwd.phi B2.fwd.rho B2.fwd.hrho_nn B2.fwd.hcontract m 2 1 (by omega) (by omega))
        (by positivity))
    have h1 := hsum2.trans (Finset.sum_le_sum hper_j)
    have hfact : ∑ j ∈ Finset.range (512 - S_step),
        (1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a * (T0 * B2.qL ^ j) * (B2.fwd.phi 2 1 * B2.fwd.rho ^ m) =
        ((1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a * T0 * (B2.fwd.phi 2 1 * B2.fwd.rho ^ m)) *
          ∑ j ∈ Finset.range (512 - S_step), B2.qL ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [hfact] at h1
    have hg := geom_sum_le_inv B2.hqL_pos.le B2.hqL_lt1 (512 - S_step)
    have hphi21 := (B2.fwd.hpos 2 1 (by norm_num) (by norm_num)).le
    have hrF := pow_nonneg B2.fwd.hrho_nn m
    have hK := B2.hK_pos
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    refine h2.trans_eq ?_
    dsimp only [T0]
    have hpow : ((2 : ℝ) ^ 256) ^ B2.fwd.a = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (256 * (B2.fwd.a - 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; have := B2.fwd.ha; omega
    rw [hpow]; ring
  -- S3: every x ∈ S3 has ¬ c1Pred x (C * D > p), so 4 * u * v < p -> 2 * (p / (u*v) + 1) ≤ (5/2) * 2^256 / (u*v)!
  have hS3 := case3_card_bound_gen B2 S_step hS_le S3 (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) t hm T0 (5 / 2) hT0 (by norm_num)
    (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2)
    (fun x hx => by
      have hxS0 := (Finset.mem_filter.mp hx).1
      have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2.1
      have hf := hx_facts x hxS0
      set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
      set u := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
      set v := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd
        (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hf.2.2.1))
      have hdot := runF_runB_dot γ 0 1 u v; rw [hB] at hdot
      simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
      have hCD_gt : ECDSAAdd.p < (runF (0, 1) γ).1 * (runF (0, 1) γ).2 := by change ¬ (runF (0, 1) γ).1 * (runF (0, 1) γ).2 ≤ ECDSAAdd.p at hnc1; omega
      have h4uv : 4 * (u * v) < ECDSAAdd.p := by
        have h1 : 4 * ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) * (u * v) ≤ ECDSAAdd.p * ECDSAAdd.p := by
          have hsq : 4 * ((runF (0, 1) γ).1 * u) * ((runF (0, 1) γ).2 * v) ≤ ((runF (0, 1) γ).1 * u + (runF (0, 1) γ).2 * v) ^ 2 := by
            zify; nlinarith [sq_nonneg (((runF (0, 1) γ).1 * u : ℤ) - ((runF (0, 1) γ).2 * v : ℤ))]
          rw [hdot] at hsq; nlinarith
        nlinarith [p_pos, Nat.mul_pos hf.2.2.1 hval.1]
      have huv_pos : (0 : ℝ) < (u : ℝ) * (v : ℝ) := mul_pos (Nat.cast_pos.mpr hf.2.2.1) (Nat.cast_pos.mpr hval.1)
      have h1 : ((ECDSAAdd.p / (u * v) : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ)) := by
        simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := u * v))
      have h2 : (1 : ℝ) ≤ (ECDSAAdd.p : ℝ) / (4 * ((u : ℝ) * (v : ℝ))) := by
        rw [one_le_div (by positivity)]; exact_mod_cast h4uv.le
      have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
      have h3 : (ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ)) ≤ (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) :=
        div_le_div_of_nonneg_right hpR huv_pos.le
      have h4 : (ECDSAAdd.p : ℝ) / (4 * ((u : ℝ) * (v : ℝ))) = (1 / 4 : ℝ) * ((ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ))) := by ring
      linarith [show (5 / 2 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) = (5 / 2 : ℝ) * ((2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ))) by ring])
    (fun x hx => (Finset.mem_filter.mp hx).2.2)
  have hS3' : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((5 / 2 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (1 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
    refine hS3.trans_eq ?_; dsimp only [T0, t]; field_simp
  have hadd := add_le_add (add_le_add hS1 hS2) hS3'
  rw [← mul_add, ← mul_add] at hadd
  exact hsplit.trans hadd

theorem badS_k0_one_reduce (S_step : Nat) (hS : 1 ≤ S_step) :
    (BadS_k0 S_step 1).card ≤ (BadS_k0 (S_step - 1) 0).card := by
  have hinj : Set.InjOn (fun x => x / 2) (BadS_k0 S_step 1 : Set Nat) := by
    intro a ha b hb heq
    have ha2 : 2 ∣ a := by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
    have hb2 : 2 ∣ b := by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
    dsimp only at heq; omega
  have hmap : Set.MapsTo (fun x => x / 2) (BadS_k0 S_step 1 : Set Nat) (BadS_k0 (S_step - 1) 0 : Set Nat) := by
    intro x hx
    have hmem := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    have h2dvd : 2 ∣ x := by simpa using hmem.2.1
    have h2mod : x % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
    have hxge2 : 2 ≤ x := Nat.le_of_dvd hx0 h2dvd
    have hodd : (x / 2) % 2 = 1 := by simpa using hmem.2.2
    have hstep1 : SkywalkNat.step (SkywalkNat.init x ECDSAAdd.p) = SkywalkNat.init (x / 2) ECDSAAdd.p := by
      unfold SkywalkNat.step SkywalkNat.init; dsimp only
      rw [if_neg (by omega), if_pos (by omega)]
    have hiter : SkywalkNat.step^[S_step - 1] (SkywalkNat.init (x / 2) ECDSAAdd.p) =
        SkywalkNat.step^[S_step] (SkywalkNat.init x ECDSAAdd.p) := by
      rw [← hstep1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hS]
    rw [Finset.mem_coe]; dsimp only
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by rw [hiter]; exact hbad.2⟩,
      by simp, by simpa using hodd⟩
  exact Finset.card_le_card_of_injOn (fun x => x / 2) hmap hinj

def H_odd (k0 : Nat) : ℝ := ∑ j ∈ Finset.range (2 ^ (k0 - 1)), (1 : ℝ) / ((2 * j + 1 : Nat) : ℝ)

def opt1Sum (k0 a2 : Nat) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (k0 - 1)), (2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) ^ a2

def opt2Sum (k0 a2 : Nat) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (k0 - 1)),
    ((2 : ℝ) ^ k0 / ((2 * j + 1 : Nat) : ℝ) + 1) * (2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) ^ a2

theorem H_odd_nonneg (k0 : Nat) : 0 ≤ H_odd k0 := Finset.sum_nonneg (fun _ _ => by positivity)

theorem H_odd_step {k0 : Nat} (hk : 2 ≤ k0) : H_odd (k0 + 1) ≤ H_odd k0 + 5 / 12 := by
  unfold H_odd
  have h1 : 2 ^ ((k0 + 1) - 1) = 2 ^ (k0 - 1) + 2 ^ (k0 - 1) := by
    rw [show (k0 + 1) - 1 = (k0 - 1) + 1 by omega, pow_succ', two_mul]
  rw [h1, Finset.sum_range_add]
  have hsplit : 2 ^ (k0 - 1) = 2 ^ (k0 - 2) + 2 ^ (k0 - 2) := by
    rw [show k0 - 1 = (k0 - 2) + 1 by omega, pow_succ', two_mul]
  have h2sum : ∑ x ∈ Finset.range (2 ^ (k0 - 1)), (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + x) + 1 : Nat) : ℝ) =
      (∑ x ∈ Finset.range (2 ^ (k0 - 2)), (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + x) + 1 : Nat) : ℝ)) +
      (∑ x ∈ Finset.range (2 ^ (k0 - 2)), (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + (2 ^ (k0 - 2) + x)) + 1 : Nat) : ℝ)) := by
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_range_add]
  rw [h2sum]
  have hA : ∑ x ∈ Finset.range (2 ^ (k0 - 2)), (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + x) + 1 : Nat) : ℝ) ≤ 1 / 4 := by
    have hper : ∀ x ∈ Finset.range (2 ^ (k0 - 2)),
        (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + x) + 1 : Nat) : ℝ) ≤ 1 / (2 : ℝ) ^ k0 := by
      intro x _
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hpow : 2 ^ k0 ≤ 2 * (2 ^ (k0 - 1) + x) + 1 := by
        rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
      exact_mod_cast hpow
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hp : (2 : ℝ) ^ k0 = 4 * (2 : ℝ) ^ (k0 - 2) := by
      conv_lhs => rw [show k0 = (k0 - 2) + 2 by omega]
      rw [pow_add]; ring
    rw [hp]; field_simp; norm_num
  have hB : ∑ x ∈ Finset.range (2 ^ (k0 - 2)), (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + (2 ^ (k0 - 2) + x)) + 1 : Nat) : ℝ) ≤ 1 / 6 := by
    have hper : ∀ x ∈ Finset.range (2 ^ (k0 - 2)),
        (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + (2 ^ (k0 - 2) + x)) + 1 : Nat) : ℝ) ≤ 1 / (6 * (2 : ℝ) ^ (k0 - 2)) := by
      intro x _
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hpow : 6 * 2 ^ (k0 - 2) ≤ 2 * (2 ^ (k0 - 1) + (2 ^ (k0 - 2) + x)) + 1 := by
        rw [show 2 ^ (k0 - 1) = 2 * 2 ^ (k0 - 2) by rw [← pow_succ', show k0 - 2 + 1 = k0 - 1 by omega]]; omega
      exact_mod_cast hpow
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; norm_num
  linarith

/-- `(1 + x)(2 - x)^a ≤ 2^a + (2 - 2^a) x` on `[0, 1]` for `a ≥ 4` (chord bound). -/
theorem opt2_chord (a : Nat) (ha : 4 ≤ a) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) * (2 - x) ^ a ≤ (2 : ℝ) ^ a + (2 - (2 : ℝ) ^ a) * x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  induction d with
  | zero =>
    have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
    have h2 : 0 ≤ x * (1 - x) * x := mul_nonneg h1 hx0
    have h3 : 0 ≤ x * (1 - x) * x * x := mul_nonneg h2 hx0
    norm_num
    nlinarith [h1, h2, h3]
  | succ d ih =>
    have hA : (0 : ℝ) ≤ 2 - x := by linarith
    have hP : (2 : ℝ) ≤ (2 : ℝ) ^ (4 + d) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (4 + d) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 := mul_le_mul_of_nonneg_left (ih (by omega)) hA
    have hx : 0 ≤ ((2 : ℝ) ^ (4 + d) - 2) * (x * (1 - x)) :=
      mul_nonneg (by linarith) (mul_nonneg hx0 (by linarith))
    rw [show 4 + (d + 1) = (4 + d) + 1 by omega, pow_succ, pow_succ]
    nlinarith [h1, hx]

/-- Tighter `opt2Sum` bound: the `2^a2 · 2^k0 / n` singular part plus the chord bound of the rest. -/
theorem opt2Sum_chord (k0 a2 : Nat) (hk : 1 ≤ k0) (ha : 4 ≤ a2) :
    opt2Sum k0 a2 ≤ (2 : ℝ) ^ a2 * (2 : ℝ) ^ k0 * H_odd k0 +
      (2 : ℝ) ^ (k0 - 1) * (2 - (2 : ℝ) ^ a2) := by
  unfold opt2Sum H_odd
  rw [Finset.mul_sum]
  have hc : (2 : ℝ) ^ (k0 - 1) * (2 - (2 : ℝ) ^ a2) =
      ∑ _j ∈ Finset.range (2 ^ (k0 - 1)), (2 - (2 : ℝ) ^ a2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hc, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have hjlt := Finset.mem_range.mp hj
  have hK : (0 : ℝ) < (2 : ℝ) ^ k0 := by positivity
  have hn : (0 : ℝ) < ((2 * j + 1 : Nat) : ℝ) := by positivity
  have hle : ((2 * j + 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ k0 := by
    have : 2 * j + 1 ≤ 2 ^ k0 := by
      rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]; omega
    exact_mod_cast this
  set n : ℝ := ((2 * j + 1 : Nat) : ℝ)
  set K : ℝ := (2 : ℝ) ^ k0
  set x : ℝ := n / K with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hK).mpr hle
  have hxpos : 0 < x := by positivity
  have hch := opt2_chord a2 ha x hx0 hx1
  have hKn : K / n = 1 / x := by rw [hxdef, one_div_div]
  rw [hKn]
  have e1 : (1 / x + 1) * (2 - x) ^ a2 = ((1 + x) * (2 - x) ^ a2) / x := by field_simp
  have e2 : (2 : ℝ) ^ a2 * (1 / n * K) = (2 : ℝ) ^ a2 / x := by rw [hxdef]; field_simp
  rw [e1, show (2 : ℝ) ^ a2 * K * (1 / n) = (2 : ℝ) ^ a2 * (1 / n * K) by ring, e2]
  rw [div_add' _ _ _ (ne_of_gt hxpos), div_le_div_iff_of_pos_right hxpos]
  linarith

/-- The `H_odd` increment `Σ_{j < 2^(k-1)} 1 / (2 (2^(k-1) + j) + 1)`. -/
noncomputable def DdH (k : Nat) : ℝ := ∑ j ∈ Finset.range (2 ^ (k - 1)), (1 : ℝ) / ((2 * (2 ^ (k - 1) + j) + 1 : Nat) : ℝ)

theorem H_odd_succ_eq (k : Nat) (hk : 1 ≤ k) : H_odd (k + 1) = H_odd k + DdH k := by
  unfold H_odd DdH
  rw [show (k + 1) - 1 = (k - 1) + 1 by omega, pow_succ, mul_two, Finset.sum_range_add]

theorem sum_range_two_mul (f : Nat → ℝ) (m : Nat) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem pair_le (m y : ℝ) (hm : 1 ≤ m) (hy : m ≤ y) :
    1 / (4 * y + 1) + 1 / (4 * y + 3) ≤ 1 / (2 * y + 1) + 1 / (32 * m ^ 3) := by
  have hy0 : 0 < y := by linarith
  have e : 1 / (4 * y + 1) + 1 / (4 * y + 3) = 1 / (2 * y + 1) + 1 / ((4 * y + 1) * (4 * y + 3) * (2 * y + 1)) := by
    field_simp; ring
  rw [e]
  have hm3 : 32 * m ^ 3 ≤ (4 * y + 1) * (4 * y + 3) * (2 * y + 1) := by
    have : m ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by linarith) hy 3
    nlinarith [sq_nonneg y, mul_pos hy0 hy0]
  have : 1 / ((4 * y + 1) * (4 * y + 3) * (2 * y + 1)) ≤ 1 / (32 * m ^ 3) :=
    one_div_le_one_div_of_le (by positivity) hm3
  linarith

theorem DdH_succ_le (k : Nat) (hk : 1 ≤ k) : DdH (k + 1) ≤ DdH k + 1 / (8 * 4 ^ k) := by
  unfold DdH
  set m := 2 ^ (k - 1) with hmdef
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have hkm : 2 ^ ((k + 1) - 1) = 2 * m := by
    rw [hmdef, show (k + 1) - 1 = (k - 1) + 1 by omega, pow_succ]; ring
  rw [hkm, sum_range_two_mul]
  have hper : ∀ i ∈ Finset.range m,
      (1 : ℝ) / ((2 * (2 * m + 2 * i) + 1 : Nat) : ℝ) + 1 / ((2 * (2 * m + (2 * i + 1)) + 1 : Nat) : ℝ) ≤
        1 / ((2 * (m + i) + 1 : Nat) : ℝ) + 1 / (32 * (m : ℝ) ^ 3) := by
    intro i _
    have := pair_le (m : ℝ) ((m : ℝ) + i) (by exact_mod_cast hm1) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    push_cast
    convert this using 2 <;> ring
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply add_le_add le_rfl
  have h4 : (4 : ℝ) ^ k = 4 * (m : ℝ) ^ 2 := by
    rw [hmdef]; push_cast
    rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [show (2 : ℝ) ^ 2 * (2 : ℝ) ^ ((k - 1) * 2) = 2 ^ (2 + (k - 1) * 2) by rw [pow_add]]
    congr 1; omega
  rw [h4]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  field_simp
  ring_nf
  nlinarith [hmpos]

theorem DdH_le (d : Nat) : DdH (8 + d) ≤ DdH 8 + 1 / (6 * 4 ^ 8) - 1 / (6 * 4 ^ (8 + d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := DdH_succ_le (8 + d) (by omega)
    rw [show 8 + (d + 1) = 8 + d + 1 by omega]
    have e : (1 : ℝ) / (6 * 4 ^ (8 + d + 1)) = 1 / (6 * 4 ^ (8 + d)) - 1 / (8 * 4 ^ (8 + d)) := by
      rw [pow_succ]; field_simp; ring
    rw [e]; linarith

theorem H_odd_ge8_c (c : ℝ) (hc : DdH 8 + 1 / (6 * 4 ^ 8) ≤ c) (k0 : Nat) (hk : 8 ≤ k0) :
    H_odd k0 ≤ H_odd 8 + ((k0 - 8 : Nat) : ℝ) * c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 8 + d - 8 = d by omega] at ih
    rw [show 8 + (d + 1) - 8 = d + 1 by omega, show 8 + (d + 1) = 8 + d + 1 by omega,
      H_odd_succ_eq _ (by omega)]
    have h1 := DdH_le d
    have h2 : (0 : ℝ) ≤ 1 / (6 * 4 ^ (8 + d)) := by positivity
    push_cast; linarith



theorem opt1Sum_ge3 (k0 a2 : Nat) (hk : 3 ≤ k0) :
    opt1Sum k0 a2 ≤ (2 : ℝ) ^ (k0 - 3) * ((2 : ℝ) ^ a2 + (7 / 4 : ℝ) ^ a2 + (3 / 2 : ℝ) ^ a2 + (5 / 4 : ℝ) ^ a2) := by
  unfold opt1Sum
  set q := 2 ^ (k0 - 3)
  have hlen : 2 ^ (k0 - 1) = q + q + q + q := by
    dsimp [q]; rw [show k0 - 1 = (k0 - 3) + 2 by omega, pow_add]; ring
  rw [hlen, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h2k : (2 : ℝ) ^ k0 = 8 * (q : ℝ) := by
    dsimp [q]; rw [show k0 = (k0 - 3) + 3 by omega, pow_add]; push_cast; ring
  have hq_nat : 0 < q := Nat.two_pow_pos _
  have hqpos : (0 : ℝ) < (q : ℝ) := by dsimp [q]; positivity
  have hblk (off : Nat) (hoff : off + q ≤ 2 ^ (k0 - 1)) (B : ℝ)
      (hbound : ∀ x < q, 2 - ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ B) :
      ∑ x ∈ Finset.range q, (2 - ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) ^ a2 ≤ (q : ℝ) * B ^ a2 := by
    refine (Finset.sum_le_sum (fun x hx => ?_)).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hxlt := Finset.mem_range.mp hx
    have hnn : 0 ≤ 2 - ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 := by
      have hlt : 2 * (off + x) + 1 ≤ 2 ^ k0 := by
        rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
      have hdiv : ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
      linarith
    exact pow_le_pow_left₀ hnn (hbound x hxlt) a2
  have hb0 := hblk 0 (by omega) 2 (fun x _ => by
    have : (0 : ℝ) ≤ ((2 * (0 + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 := by positivity
    linarith)
  have hb1 := hblk q (by omega) (7 / 4) (fun x _ => by
    rw [h2k]
    have h1 : (2 * (q : ℝ)) ≤ ((2 * (q + x) + 1 : Nat) : ℝ) := by push_cast; linarith
    have h2 : (1 / 4 : ℝ) ≤ ((2 * (q + x) + 1 : Nat) : ℝ) / (8 * (q : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith)
  have hb2 := hblk (q + q) (by omega) (3 / 2) (fun x _ => by
    rw [h2k]
    have h1 : (4 * (q : ℝ)) ≤ ((2 * (q + q + x) + 1 : Nat) : ℝ) := by push_cast; linarith
    have h2 : (1 / 2 : ℝ) ≤ ((2 * (q + q + x) + 1 : Nat) : ℝ) / (8 * (q : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith)
  have hb3 := hblk (q + q + q) (by omega) (5 / 4) (fun x _ => by
    rw [h2k]
    have h1 : (6 * (q : ℝ)) ≤ ((2 * (q + q + q + x) + 1 : Nat) : ℝ) := by push_cast; linarith
    have h2 : (3 / 4 : ℝ) ≤ ((2 * (q + q + q + x) + 1 : Nat) : ℝ) / (8 * (q : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith)
  have h0' : ∑ x ∈ Finset.range q, (2 - ((2 * x + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) ^ a2 ≤ (q : ℝ) * (2 : ℝ) ^ a2 := by
    simpa only [Nat.zero_add] using hb0
  have hqR : (q : ℝ) = (2 : ℝ) ^ (k0 - 3) := by dsimp [q]; norm_cast
  rw [← hqR]; linarith

theorem badS_k0_opt1_gen (F1 : FwdSpec) (B2 : BackSpec) (S_step k0 m e : Nat) (wb : Bool)
    (hS_le : S_step ≤ 512) (hk0 : 2 ≤ k0) (ht : 2 * k0 + m ≤ S_step) :
    ((BadS_k0 S_step k0).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (2 : ℝ) ^ (128 * (F1.a - 2)) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => F1.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum * F1.rho ^ m +
      (1 / B2.K) * (2 : ℝ) ^ (256 * (B2.fwd.a - 1)) *
        (if wb then B2.fwd.phi 1 1 * opt1Sum k0 B2.fwd.a / (2 : ℝ) ^ (B2.fwd.a * k0)
         else B2.fwd.phi 2 1 * B2.fwd.rhoEO ^ (k0 - 1)) * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e +
      (5 / 2 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (2 * k0 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
  set Sk := BadS_k0 S_step k0
  set t : Nat := 2 * k0 + m
  set T0 : ℝ := 1 / (2 : ℝ) ^ e
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  let c1Pred : Nat → Prop := fun x =>
    let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
    (runF (0, 1) γ).1 * (runF (0, 1) γ).2 ≤ ECDSAAdd.p
  let c3Pred : Nat → Prop := fun x =>
    ∀ L, S_step + 1 ≤ L → L ≤ 512 →
      SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ →
      T0 * B2.qL ^ (L - (S_step + 1)) <
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)
  set S1 := Sk.filter c1Pred
  set S2 := Sk.filter (fun x => ¬ c1Pred x ∧ ¬ c3Pred x)
  set S3 := Sk.filter (fun x => ¬ c1Pred x ∧ c3Pred x)
  have hsplit : (Sk.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    have hsub : Sk ⊆ S1 ∪ (S2 ∪ S3) := by
      intro x hx
      by_cases h1 : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · by_cases h3 : c3Pred x
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le S2 S3
    have hnat : Sk.card ≤ S1.card + S2.card + S3.card := by omega
    exact_mod_cast hnat
  let pref : List StepKind := List.replicate k0 .E ++ [.O1]
  let g1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1)
  let g2 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m
  have hrunF_pref : runF (0, 1) pref = (2, 1) := by
    have hrep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
    rw [runF_append, hrep]; rfl
  have hx_facts : ∀ x ∈ Sk,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) t = pref ++ g1 x ++ g2 x ∧
      g1 x ∈ pathsOf eo0Kinds (k0 - 1) ∧
      g2 x ∈ pathsOf allKinds m ∧
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤
          (2 - ((runF (2, 1) (g1 x)).2 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x k0 hmem.2.1 hmem.2.2 hxp
    obtain ⟨hEO, _, _, _, hsumR⟩ := forced_eo0_phase x k0 (by omega) hmem.2.1 hmem.2.2 hxp
    have hu_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u := iter_alive_of_u_ne_zero _ ht hbad.2
    have htr_2k : traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0) = pref ++ g1 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) (k0 - 1)
      rw [show (k0 + 1) + (k0 - 1) = 2 * k0 by omega, htr1] at h1; exact h1
    have htr_t : traceKinds (SkywalkNat.init x ECDSAAdd.p) t = pref ++ g1 x ++ g2 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m; rw [htr_2k] at h1; exact h1
    have hCpos : 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 := by
      rw [htr_t, runF_append, runF_append, hrunF_pref]
      have h1 := runF_pos (g1 x) (by omega : 0 < 2) (by omega : 0 < 1)
      exact (runF_pos (g2 x) h1.1 h1.2).1
    exact ⟨hx0, hxp, hu_t, htr_t, mem_pathsOf.mpr ⟨traceKinds_length _ _, hEO⟩,
      mem_pathsOf_all (traceKinds_length _ _), hsumR, hCpos⟩
  let pairList : List (List StepKind × List StepKind) :=
    (pathsOf eo0Kinds (k0 - 1)).flatMap (fun γ1 => (pathsOf allKinds m).map (fun γ2 => (γ1, γ2)))
  have hpair_mem : ∀ x ∈ Sk, (g1 x, g2 x) ∈ pairList := fun x hx => by
    have hf := hx_facts x hx
    exact List.mem_flatMap.mpr ⟨g1 x, hf.2.2.2.2.1, List.mem_map.mpr ⟨g2 x, hf.2.2.2.2.2.1, rfl⟩⟩
  -- S1
  have hS1 : (S1.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ (128 * (F1.a - 2)) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => F1.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum * F1.rho ^ m) := by
    have hfib := card_le_list_sum_fiber S1 pairList (fun x => (g1 x, g2 x)) (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
    have hper : ∀ p12 ∈ pairList,
        ((S1.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
          (2 : ℝ) ^ 256 * (2 : ℝ) ^ (128 * (F1.a - 2)) *
            F1.phi (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2 := by
      rintro ⟨γ1, γ2⟩ _
      set F := S1.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      have hpos := runF_pos γ2 hpos1.1 hpos1.2
      set C := (runF (runF (2, 1) γ1) γ2).1
      set D := (runF (runF (2, 1) γ1) γ2).2
      have hC_R : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hpos.1
      have hD_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hpos.2
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0_S1 := (Finset.mem_filter.mp hx0).1
        have hx0_Sk := (Finset.mem_filter.mp hx0_S1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0_S1).2
        have hp0 := (Finset.mem_filter.mp hx0).2
        have htr0 := (hx_facts x0 hx0_Sk).2.2.2.1
        rw [(Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2] at htr0
        have hF_eq : runF (0, 1) (pref ++ γ1 ++ γ2) = runF (runF (2, 1) γ1) γ2 := by rw [runF_append, runF_append, hrunF_pref]
        have hCD_le : C * D ≤ ECDSAAdd.p := by dsimp only [c1Pred] at hc1_0; rwa [htr0, hF_eq] at hc1_0
        have hcop := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        rw [runF_append] at hcop
        have hcF := forward_prefix_fiber_card F
          (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; ⟨hf.1, hf.2.1⟩)
          t (pref ++ γ1 ++ γ2)
          (fun x hx => by
            have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
            exact ⟨by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1⟩)
          (by rw [hF_eq]; exact hpos.1) (by rw [hF_eq]; exact hpos.2) (by rw [hF_eq]; exact hcop)
        rw [hF_eq] at hcF
        have hdiv : ((ECDSAAdd.p / (C * D) + 1 : Nat) : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / ((C : ℝ) * D) := by
          have h1 : ((ECDSAAdd.p / (C * D) : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) / ((C : ℝ) * D) := by
            simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := C * D))
          have h2 : (1 : ℝ) ≤ (ECDSAAdd.p : ℝ) / ((C : ℝ) * D) := (one_le_div (by positivity)).mpr (by exact_mod_cast hCD_le)
          have h3 : (ECDSAAdd.p : ℝ) / ((C : ℝ) * D) ≤ (2 : ℝ) ^ 256 / ((C : ℝ) * D) :=
            div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
          push_cast; linarith [show (2 : ℝ) ^ 256 / ((C : ℝ) * D) + (2 : ℝ) ^ 256 / ((C : ℝ) * D) = 2 * (2 : ℝ) ^ 256 / ((C : ℝ) * D) by ring]
        have hsqM : ((2 : ℝ) ^ 256) ^ (F1.a - 2) ≤ ((2 : ℝ) ^ (128 * (F1.a - 2))) ^ 2 := by
          rw [← pow_mul, ← pow_mul]; apply le_of_eq; congr 1; omega
        have hinv := F1.hinv _ _ ((2 : ℝ) ^ 256) ((2 : ℝ) ^ (128 * (F1.a - 2))) hC_R hD_R (by positivity) (by positivity)
          (by exact_mod_cast hCD_le.trans p_lt_256.le) hsqM
        have hcardR : (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / ((C : ℝ) * D) := (Nat.cast_le.mpr hcF).trans hdiv
        calc (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 * (1 / ((C : ℝ) * D)) := by linarith [show 2 * (2 : ℝ) ^ 256 / ((C : ℝ) * D) = 2 * (2 : ℝ) ^ 256 * (1 / ((C : ℝ) * D)) by ring]
          _ ≤ 2 * (2 : ℝ) ^ 256 * (((2 : ℝ) ^ (128 * (F1.a - 2)) / 2) * F1.phi C D) := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (128 * (F1.a - 2)) * F1.phi C D := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := F1.hpos _ _ hC_R hD_R; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1
    dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
    have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
        (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
          (fun p12 => F1.phi (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2)).sum ≤
        F1.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * F1.rho ^ m := fun γ1 _ => by
      simp only [List.map_map, Function.comp_def]
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      simpa only [Prod.mk.eta] using sum_pathsAll_F F1.phi F1.rho F1.hrho_nn F1.hcontract m (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 hpos1.1 hpos1.2
    have h2 := list_sum_map_le _ _ _ hinner
    have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => F1.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * F1.rho ^ m)).sum =
        F1.rho ^ m * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => F1.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum := by
      rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
    rw [hpull] at h2
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine h4.trans_eq ?_; ring
  -- S2
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((1 / B2.K) * (2 : ℝ) ^ (256 * (B2.fwd.a - 1)) *
        (if wb then B2.fwd.phi 1 1 * opt1Sum k0 B2.fwd.a / (2 : ℝ) ^ (B2.fwd.a * k0)
         else B2.fwd.phi 2 1 * B2.fwd.rhoEO ^ (k0 - 1)) * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e) := by
    let SL2 : Nat → Finset Nat := fun j =>
      S2.filter (fun x => SkywalkNat.step^[S_step + j] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ ∧
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤ T0 * B2.qL ^ j)
    have hcov2 : S2 ⊆ (Finset.range (512 - S_step)).biUnion SL2 := by
      intro x hx
      have hnc3 : ¬ c3Pred x := (Finset.mem_filter.mp hx).2.2
      dsimp only [c3Pred] at hnc3; push_neg at hnc3
      obtain ⟨L, hL1, hL2, hterm, hle⟩ := hnc3
      exact Finset.mem_biUnion.mpr ⟨L - (S_step + 1), Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hx, by rwa [show S_step + (L - (S_step + 1)) = L - 1 by omega], hle⟩⟩
    have hsum2 : (S2.card : ℝ) ≤ ∑ j ∈ Finset.range (512 - S_step), ((SL2 j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    set pref2 : ℝ := if wb then B2.fwd.phi 1 1 * opt1Sum k0 B2.fwd.a / (2 : ℝ) ^ (B2.fwd.a * k0)
                     else B2.fwd.phi 2 1 * B2.fwd.rhoEO ^ (k0 - 1)
    have hper_j : ∀ j ∈ Finset.range (512 - S_step),
        ((SL2 j).card : ℝ) ≤ (1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a * (T0 * B2.qL ^ j) * (pref2 * B2.fwd.rho ^ m) := by
      intro j _
      have hfib := card_le_list_sum_fiber (SL2 j) pairList (fun x => (g1 x, g2 x))
        (fun x hx => hpair_mem x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
      cases wb with
      | false =>
        have hper_p : ∀ p12 ∈ pairList,
            (((SL2 j).filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
              (1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a * (T0 * B2.qL ^ j) *
                B2.fwd.phi (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2 := by
          rintro ⟨γ1, γ2⟩ _
          set F := (SL2 j).filter (fun x => (g1 x, g2 x) = (γ1, γ2))
          have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
          have hpos := runF_pos γ2 hpos1.1 hpos1.2
          set C := (runF (runF (2, 1) γ1) γ2).1; set D := (runF (runF (2, 1) γ1) γ2).2
          have hC_R : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hpos.1
          have hD_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hpos.2
          by_cases hne : F.Nonempty
          · obtain ⟨x0, hx0⟩ := hne
            have hx0_SL2 := (Finset.mem_filter.mp hx0).1
            have hx0_S2 := (Finset.mem_filter.mp hx0_SL2).1
            have hx0_Sk := (Finset.mem_filter.mp hx0_S2).1
            have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0_S2).2.1
            have hpsi_le := (Finset.mem_filter.mp hx0_SL2).2.2
            have hp0 := (Finset.mem_filter.mp hx0).2
            have hf0 := hx_facts x0 hx0_Sk
            have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t = pref ++ γ1 ++ γ2 := by
              rw [hf0.2.2.2.1, (Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2]
            have hF_eq : runF (0, 1) (pref ++ γ1 ++ γ2) = runF (runF (2, 1) γ1) γ2 := by rw [runF_append, runF_append, hrunF_pref]
            have hCD_gt : ECDSAAdd.p < C * D := by dsimp only [c1Pred] at hnc1; rw [htr0, hF_eq] at hnc1; change ¬ C * D ≤ ECDSAAdd.p at hnc1; omega
            have hcop := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
            rw [runF_append] at hcop
            have hcF := forward_prefix_fiber_card F
              (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1; ⟨hf.1, hf.2.1⟩)
              t (pref ++ γ1 ++ γ2)
              (fun x hx => by
                have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
                have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
                exact ⟨by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1⟩)
              (by rw [hF_eq]; exact hpos.1) (by rw [hF_eq]; exact hpos.2) (by rw [hF_eq]; exact hcop)
            rw [hF_eq, Nat.div_eq_of_lt hCD_gt] at hcF
            have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
            have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t p_pos p_odd
              (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hf0.2.2.1))
            rw [htr0] at hB0
            have hdot0 := runF_runB_dot (pref ++ γ1 ++ γ2) 0 1
              (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
            rw [hB0, hF_eq] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
            have hcoup := B2.hcoup _ _ _ _ hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.1) (Nat.cast_pos.mpr hval0.1)
            have hlinR : (C : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                (D : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
              exact_mod_cast hdot0.le.trans p_lt_256.le
            have hphiF_pos := B2.fwd.hpos _ _ hC_R hD_R; have hqpos := B2.hqL_pos; have hKpos := B2.hK_pos
            have h1 := hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_le hphiF_pos.le)
              (pow_le_pow_left₀ (by positivity) hlinR B2.fwd.a) (by positivity) (by positivity))
            have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / B2.K)
            rw [one_div_mul_cancel hKpos.ne'] at h2
            exact hcard1.trans (h2.trans_eq (by ring))
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
            have := B2.fwd.hpos _ _ hC_R hD_R; have := B2.hK_pos; have := B2.hqL_pos; positivity
        have h1 := hfib.trans (list_sum_map_le _ _ _ hper_p)
        rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
        have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
            (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
              (fun p12 => B2.fwd.phi (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2)).sum ≤
            B2.fwd.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * B2.fwd.rho ^ m := fun γ1 _ => by
          simp only [List.map_map, Function.comp_def]
          have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
          simpa only [Prod.mk.eta] using sum_pathsAll_F B2.fwd.phi B2.fwd.rho B2.fwd.hrho_nn B2.fwd.hcontract m (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 hpos1.1 hpos1.2
        have h2 := list_sum_map_le _ _ _ hinner
        have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => B2.fwd.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * B2.fwd.rho ^ m)).sum =
            B2.fwd.rho ^ m * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => B2.fwd.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum := by
          rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
        rw [hpull] at h2
        have h3 := h2.trans (mul_le_mul_of_nonneg_left (sum_pathsEO0_F B2.fwd.phi B2.fwd.rhoEO B2.fwd.hrhoEO_nn B2.fwd.heo0 (k0 - 1) 2 1 (by omega) (by omega)) (pow_nonneg B2.fwd.hrho_nn m))
        have := B2.hK_pos; have := B2.hqL_pos
        refine (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))).trans_eq ?_
        simp only [pref2, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one]; ring
      | true =>
        have hper_p : ∀ p12 ∈ pairList,
            (((SL2 j).filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
              ((1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a / (2 : ℝ) ^ (B2.fwd.a * k0) * (T0 * B2.qL ^ j)) *
                ((2 - ((runF (2, 1) p12.1).2 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a *
                  B2.fwd.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2) := by
          rintro ⟨γ1, γ2⟩ hp12
          set F := (SL2 j).filter (fun x => (g1 x, g2 x) = (γ1, γ2))
          have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
          have hC'_R : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) := by exact_mod_cast hpos'.1
          have hD'_R : (0 : ℝ) < ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hpos'.2
          have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := by
            obtain ⟨γ1', h1', h2'⟩ := List.mem_flatMap.mp hp12
            obtain ⟨_, _, heq⟩ := List.mem_map.mp h2'; rwa [(Prod.mk.inj heq).1.symm]
          have hD0_le : (runF (2, 1) γ1).2 < 2 ^ k0 := by
            have hlen1 := (mem_pathsOf.mp hγ1_mem).1
            have hEO1 := (mem_pathsOf.mp hγ1_mem).2
            have hind : ∀ (l : List StepKind), (∀ k ∈ l, k ∈ eo0Kinds) →
                (runF (2, 1) l).1 = 2 ^ (l.length + 1) ∧ (runF (2, 1) l).2 < 2 ^ (l.length + 1) := by
              intro l hl
              induction l using List.reverseRecOn with
              | nil => simp [runF]
              | append_singleton l k ih =>
                obtain ⟨hCl, hDl⟩ := ih (fun x hx => hl x (List.mem_append_left _ hx))
                have hk : k ∈ eo0Kinds := hl k (List.mem_append_right _ List.mem_cons_self)
                rw [runF_append, runF_cons, runF_nil, List.length_append, List.length_singleton]
                simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl <;> (simp only [stepF]; rw [hCl, pow_succ']; constructor <;> omega)
            have h := (hind γ1 hEO1).2; rwa [hlen1, Nat.sub_add_cancel (by omega)] at h
          have h2sub_nn : 0 ≤ 2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 := by
            have : ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hD0_le.le)
            linarith
          by_cases hne : F.Nonempty
          · obtain ⟨x0, hx0⟩ := hne
            have hx0_SL2 := (Finset.mem_filter.mp hx0).1
            have hx0_S2 := (Finset.mem_filter.mp hx0_SL2).1
            have hx0_Sk := (Finset.mem_filter.mp hx0_S2).1
            have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0_S2).2.1
            have hpsi_le := (Finset.mem_filter.mp hx0_SL2).2.2
            have hp0 := (Finset.mem_filter.mp hx0).2
            have hf0 := hx_facts x0 hx0_Sk
            have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t = pref ++ γ1 ++ γ2 := by
              rw [hf0.2.2.2.1, (Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2]
            have hF_eq : runF (0, 1) (pref ++ γ1 ++ γ2) = runF (runF (2, 1) γ1) γ2 := by rw [runF_append, runF_append, hrunF_pref]
            have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
            have hpos := runF_pos γ2 hpos1.1 hpos1.2
            have hCD_gt : ECDSAAdd.p < (runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 := by
              dsimp only [c1Pred] at hnc1; rw [htr0, hF_eq] at hnc1; omega
            have hcop := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
            rw [runF_append] at hcop
            have hcF := forward_prefix_fiber_card F
              (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1; ⟨hf.1, hf.2.1⟩)
              t (pref ++ γ1 ++ γ2)
              (fun x hx => by
                have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
                have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
                exact ⟨by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1⟩)
              (by rw [hF_eq]; exact hpos.1) (by rw [hF_eq]; exact hpos.2) (by rw [hF_eq]; exact hcop)
            rw [hF_eq, Nat.div_eq_of_lt hCD_gt] at hcF
            have hval2 := SkywalkNat.iter_valid (2 * k0) (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
            have hval_t := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
            have hB2 := runB_traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m hval2.1 hval2.2.1
              (fun i hi => by rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (show i + 2 * k0 ≤ t by omega) (Nat.ne_of_gt hf0.2.2.1))
            have htr_g2 : traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m = γ2 := (Prod.mk.inj hp0).2
            rw [htr_g2, ← Function.iterate_add_apply, show m + 2 * k0 = t by omega] at hB2
            have hdot' := runF_runB_dot γ2 1 1 (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
            rw [hB2] at hdot'; simp only [one_mul] at hdot'
            have hlinR : ((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤
                (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 := by
              have heqR : ((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                  ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) =
                  ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                  ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast hdot'
              rw [heqR, ← (Prod.mk.inj hp0).1]; exact hf0.2.2.2.2.2.2.1
            have hcoup := B2.hcoup _ _ _ _ hC'_R hD'_R (Nat.cast_pos.mpr hf0.2.2.1) (Nat.cast_pos.mpr hval_t.1)
            have hphiF_pos := B2.fwd.hpos _ _ hC'_R hD'_R; have hqpos := B2.hqL_pos; have hKpos := B2.hK_pos
            have h1 := hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_le hphiF_pos.le)
              (pow_le_pow_left₀ (by positivity) hlinR B2.fwd.a) (by positivity) (by positivity))
            have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / B2.K)
            rw [one_div_mul_cancel hKpos.ne'] at h2
            refine hcard1.trans (h2.trans_eq ?_)
            rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k0 B2.fwd.a]; ring
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
            have := B2.fwd.hpos _ _ hC'_R hD'_R; have := B2.hK_pos; have := B2.hqL_pos; positivity
        have h1 := hfib.trans (list_sum_map_le _ _ _ hper_p)
        rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
        have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
            (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
              (fun p12 => (2 - ((runF (2, 1) p12.1).2 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a *
                B2.fwd.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2)).sum ≤
            (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) := fun γ1 hγ1 => by
          simp only [List.map_map, Function.comp_def]
          rw [list_sum_mul_left]
          have hlen1 := (mem_pathsOf.mp hγ1).1; have hEO1 := (mem_pathsOf.mp hγ1).2
          have hD0_le : (runF (2, 1) γ1).2 < 2 ^ k0 := by
            have hind : ∀ (l : List StepKind), (∀ k ∈ l, k ∈ eo0Kinds) →
                (runF (2, 1) l).1 = 2 ^ (l.length + 1) ∧ (runF (2, 1) l).2 < 2 ^ (l.length + 1) := by
              intro l hl
              induction l using List.reverseRecOn with
              | nil => simp [runF]
              | append_singleton l k ih =>
                obtain ⟨hCl, hDl⟩ := ih (fun x hx => hl x (List.mem_append_left _ hx))
                have hk : k ∈ eo0Kinds := hl k (List.mem_append_right _ List.mem_cons_self)
                rw [runF_append, runF_cons, runF_nil, List.length_append, List.length_singleton]
                simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl <;> (simp only [stepF]; rw [hCl, pow_succ']; constructor <;> omega)
            have h := (hind γ1 hEO1).2; rwa [hlen1, Nat.sub_add_cancel (by omega)] at h
          have hnn : 0 ≤ 2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 := by
            have : ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hD0_le.le); linarith
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Nat.cast_one] using sum_pathsAll_F B2.fwd.phi B2.fwd.rho B2.fwd.hrho_nn B2.fwd.hcontract m 1 1 (by omega) (by omega))
            (pow_nonneg hnn _)
        have h2 := list_sum_map_le _ _ _ hinner
        have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m))).sum =
            (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a)).sum := by
          rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
        rw [hpull, eo0_sum_eq (k0 - 1) (fun d0 => (2 - (d0 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a)] at h2
        have := B2.hK_pos; have := B2.hqL_pos
        refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
        simp only [pref2, ↓reduceIte, opt1Sum]; ring
    have h1 := hsum2.trans (Finset.sum_le_sum hper_j)
    have hfact : ∑ j ∈ Finset.range (512 - S_step),
        (1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a * (T0 * B2.qL ^ j) * (pref2 * B2.fwd.rho ^ m) =
        ((1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a * T0 * (pref2 * B2.fwd.rho ^ m)) *
          ∑ j ∈ Finset.range (512 - S_step), B2.qL ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [hfact] at h1
    have hpref_nn : 0 ≤ pref2 := by
      dsimp only [pref2]; split_ifs
      · have h11 := (B2.fwd.hpos 1 1 (by norm_num) (by norm_num)).le
        have hs : 0 ≤ opt1Sum k0 B2.fwd.a := Finset.sum_nonneg (fun j hj => by
          have hjlt := Finset.mem_range.mp hj
          have hlt : 2 * j + 1 ≤ 2 ^ k0 := by
            rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
          have : ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
          exact pow_nonneg (by linarith) _)
        positivity
      · have h21 := (B2.fwd.hpos 2 1 (by norm_num) (by norm_num)).le
        have heo := pow_nonneg B2.fwd.hrhoEO_nn (k0 - 1); positivity
    have hg := geom_sum_le_inv B2.hqL_pos.le B2.hqL_lt1 (512 - S_step)
    have hrF := pow_nonneg B2.fwd.hrho_nn m; have hK := B2.hK_pos
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    refine h2.trans_eq ?_
    dsimp only [T0, pref2]
    have hpow : ((2 : ℝ) ^ 256) ^ B2.fwd.a = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (256 * (B2.fwd.a - 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; have := B2.fwd.ha; omega
    rw [hpow]; ring
  -- S3
  have hS3 := case3_card_bound_gen B2 S_step hS_le S3 (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) t ht T0 (5 / 2) hT0 (by norm_num)
    (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.2)
    (fun x hx => by
      have hxSk := (Finset.mem_filter.mp hx).1
      have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2.1
      have hf := hx_facts x hxSk
      set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
      set u := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
      set v := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd
        (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hf.2.2.1))
      have hdot := runF_runB_dot γ 0 1 u v; rw [hB] at hdot
      simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
      have hCD_gt : ECDSAAdd.p < (runF (0, 1) γ).1 * (runF (0, 1) γ).2 := by change ¬ (runF (0, 1) γ).1 * (runF (0, 1) γ).2 ≤ ECDSAAdd.p at hnc1; omega
      have h4uv : 4 * (u * v) < ECDSAAdd.p := by
        have h1 : 4 * ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) * (u * v) ≤ ECDSAAdd.p * ECDSAAdd.p := by
          have hsq : 4 * ((runF (0, 1) γ).1 * u) * ((runF (0, 1) γ).2 * v) ≤ ((runF (0, 1) γ).1 * u + (runF (0, 1) γ).2 * v) ^ 2 := by
            zify; nlinarith [sq_nonneg (((runF (0, 1) γ).1 * u : ℤ) - ((runF (0, 1) γ).2 * v : ℤ))]
          rw [hdot] at hsq; nlinarith
        nlinarith [p_pos, Nat.mul_pos hf.2.2.1 hval.1]
      have huv_pos : (0 : ℝ) < (u : ℝ) * (v : ℝ) := mul_pos (Nat.cast_pos.mpr hf.2.2.1) (Nat.cast_pos.mpr hval.1)
      have h1 : ((ECDSAAdd.p / (u * v) : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ)) := by
        simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := u * v))
      have h2 : (1 : ℝ) ≤ (ECDSAAdd.p : ℝ) / (4 * ((u : ℝ) * (v : ℝ))) := by
        rw [one_le_div (by positivity)]; exact_mod_cast h4uv.le
      have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
      have h3 : (ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ)) ≤ (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) :=
        div_le_div_of_nonneg_right hpR huv_pos.le
      have h4 : (ECDSAAdd.p : ℝ) / (4 * ((u : ℝ) * (v : ℝ))) = (1 / 4 : ℝ) * ((ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ))) := by ring
      linarith [show (5 / 2 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) = (5 / 2 : ℝ) * ((2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ))) by ring])
    (fun x hx => (Finset.mem_filter.mp hx).2.2)
  have hS3' : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((5 / 2 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (2 * k0 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
    refine hS3.trans_eq ?_; dsimp only [T0, t]; field_simp
  have hadd := add_le_add (add_le_add hS1 hS2) hS3'
  rw [← mul_add, ← mul_add] at hadd
  exact hsplit.trans hadd

theorem badS_k0_opt2_gen (F1 : FwdSpec) (B2 : BackSpec) (S_step k0 m e : Nat)
    (hS_le : S_step ≤ 512) (hk0 : 2 ≤ k0) (ht : 2 * k0 + m ≤ S_step) :
    ((BadS_k0 S_step k0).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (H_odd k0 + 1 / 2) * powHalfHi (F1.a - 2) * (2 : ℝ) ^ (128 * (F1.a - 2)) / (2 : ℝ) ^ ((F1.a - 1) * k0) *
        F1.phi 1 1 * F1.rho ^ m +
      (1 / B2.K) * opt2Sum k0 B2.fwd.a * (2 : ℝ) ^ (256 * (B2.fwd.a - 1)) / (2 : ℝ) ^ (B2.fwd.a * k0) *
        B2.fwd.phi 1 1 * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e +
      (3 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (2 * k0 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
  set Sk := BadS_k0 S_step k0
  set t : Nat := 2 * k0 + m
  set T0 : ℝ := 1 / (2 : ℝ) ^ e
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  let pref : List StepKind := List.replicate k0 .E ++ [.O1]
  let g1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1)
  let g2 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m
  let c1Pred : Nat → Prop := fun x =>
    4 ^ k0 * (runF (1, 1) (g2 x)).1 * (runF (1, 1) (g2 x)).2 ≤ 2 * ECDSAAdd.p
  let c3Pred : Nat → Prop := fun x =>
    ∀ L, S_step + 1 ≤ L → L ≤ 512 →
      SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ →
      T0 * B2.qL ^ (L - (S_step + 1)) <
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)
  set S1 := Sk.filter c1Pred
  set S2 := Sk.filter (fun x => ¬ c1Pred x ∧ ¬ c3Pred x)
  set S3 := Sk.filter (fun x => ¬ c1Pred x ∧ c3Pred x)
  have hsplit : (Sk.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    have hsub : Sk ⊆ S1 ∪ (S2 ∪ S3) := by
      intro x hx
      by_cases h1 : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · by_cases h3 : c3Pred x
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le S2 S3
    have hnat : Sk.card ≤ S1.card + S2.card + S3.card := by omega
    exact_mod_cast hnat
  have hrunF_pref : runF (0, 1) pref = (2, 1) := by
    have hrep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
    rw [runF_append, hrep]; rfl
  have hEO_props : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
      γ1.length = k0 - 1 ∧ (runF (2, 1) γ1).1 = 2 ^ k0 ∧ (runF (2, 1) γ1).2 < 2 ^ k0 := by
    intro γ1 hγ1
    have hlen1 := (mem_pathsOf.mp hγ1).1; have hEO1 := (mem_pathsOf.mp hγ1).2
    have hind : ∀ (l : List StepKind), (∀ k ∈ l, k ∈ eo0Kinds) →
        (runF (2, 1) l).1 = 2 ^ (l.length + 1) ∧ (runF (2, 1) l).2 < 2 ^ (l.length + 1) := by
      intro l hl
      induction l using List.reverseRecOn with
      | nil => simp [runF]
      | append_singleton l k ih =>
        obtain ⟨hCl, hDl⟩ := ih (fun x hx => hl x (List.mem_append_left _ hx))
        have hk : k ∈ eo0Kinds := hl k (List.mem_append_right _ List.mem_cons_self)
        rw [runF_append, runF_cons, runF_nil, List.length_append, List.length_singleton]
        simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> (simp only [stepF]; rw [hCl, pow_succ']; constructor <;> omega)
    have h := hind γ1 hEO1
    rw [hlen1, Nat.sub_add_cancel (by omega)] at h
    exact ⟨hlen1, h.1, h.2⟩
  have hx_facts : ∀ x ∈ Sk,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) t = pref ++ g1 x ++ g2 x ∧
      g1 x ∈ pathsOf eo0Kinds (k0 - 1) ∧
      g2 x ∈ pathsOf allKinds m ∧
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
       (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0 < 2 * ECDSAAdd.p ∧
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤
          (2 - ((runF (2, 1) (g1 x)).2 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x k0 hmem.2.1 hmem.2.2 hxp
    obtain ⟨hEO, _, _, hnat_lt, hsumR⟩ := forced_eo0_phase x k0 (by omega) hmem.2.1 hmem.2.2 hxp
    have hu_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u := iter_alive_of_u_ne_zero _ ht hbad.2
    have htr_2k : traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0) = pref ++ g1 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) (k0 - 1)
      rw [show (k0 + 1) + (k0 - 1) = 2 * k0 by omega, htr1] at h1; exact h1
    have htr_t : traceKinds (SkywalkNat.init x ECDSAAdd.p) t = pref ++ g1 x ++ g2 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m; rw [htr_2k] at h1; exact h1
    have hCpos : 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 := by
      rw [htr_t, runF_append, runF_append, hrunF_pref]
      have h1 := runF_pos (g1 x) (by omega : 0 < 2) (by omega : 0 < 1)
      exact (runF_pos (g2 x) h1.1 h1.2).1
    exact ⟨hx0, hxp, hu_t, htr_t, mem_pathsOf.mpr ⟨traceKinds_length _ _, hEO⟩,
      mem_pathsOf_all (traceKinds_length _ _), hnat_lt, hsumR, hCpos⟩
  let pairList : List (List StepKind × List StepKind) :=
    (pathsOf eo0Kinds (k0 - 1)).flatMap (fun γ1 => (pathsOf allKinds m).map (fun γ2 => (γ1, γ2)))
  have hpair_mem : ∀ x ∈ Sk, (g1 x, g2 x) ∈ pairList := fun x hx => by
    have hf := hx_facts x hx
    exact List.mem_flatMap.mpr ⟨g1 x, hf.2.2.2.2.1, List.mem_map.mpr ⟨g2 x, hf.2.2.2.2.2.1, rfl⟩⟩
  -- S1
  have hS1 : (S1.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((H_odd k0 + 1 / 2) * powHalfHi (F1.a - 2) * (2 : ℝ) ^ (128 * (F1.a - 2)) / (2 : ℝ) ^ ((F1.a - 1) * k0) *
        F1.phi 1 1 * F1.rho ^ m) := by
    have hfib := card_le_list_sum_fiber S1 pairList (fun x => (g1 x, g2 x)) (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
    set Mh : ℝ := powHalfHi (F1.a - 2) * (2 : ℝ) ^ (128 * (F1.a - 2)) / (2 : ℝ) ^ ((F1.a - 2) * k0)
    have hMh_pos : 0 < Mh := by dsimp [Mh]; have := powHalfHi_pos (F1.a - 2); positivity
    have hper : ∀ p12 ∈ pairList,
        ((S1.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
          ((2 : ℝ) ^ 256 * Mh) *
            ((1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) p12.1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) *
              F1.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2) := by
      rintro ⟨γ1, γ2⟩ hp12
      set F := S1.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
      have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      have hC'_R : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) := by exact_mod_cast hpos'.1
      have hD'_R : (0 : ℝ) < ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hpos'.2
      have hD0_R : (0 : ℝ) < ((runF (2, 1) γ1).2 : ℝ) := by exact_mod_cast hpos1.2
      obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
      obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
      have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
      have hγ2_len : γ2.length = m := (mem_pathsOf.mp ((Prod.mk.inj heqp).2 ▸ hγ2'')).1
      obtain ⟨hγ1_len, hC1, hD1_lt⟩ := hEO_props γ1 hγ1_mem
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0_S1 := (Finset.mem_filter.mp hx0).1
        have hx0_Sk := (Finset.mem_filter.mp hx0_S1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0_S1).2
        have hp0 := (Finset.mem_filter.mp hx0).2
        have hCD'_le : 4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 ≤ 2 * ECDSAAdd.p := by
          dsimp only [c1Pred] at hc1_0; rwa [(Prod.mk.inj hp0).2] at hc1_0
        have hcF := forward_opt2_fiber_card F k0 m (by omega) γ1 γ2 hγ1_len hγ2_len hC1 hD1_lt
          (fun x hx => by
            have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
            exact ⟨hf.1, hf.2.1, by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1, hf.2.2.2.2.2.2.1⟩)
        have hCD'_R : ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / (4 : ℝ) ^ k0 := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : (4 : ℝ) ^ k0 * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (ECDSAAdd.p : ℝ) := by
            exact_mod_cast hCD'_le
          have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
          linarith
        have h1_le : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / ((4 : ℝ) ^ k0 * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) := by
          rw [one_le_div (by positivity)]
          have h1 : (4 : ℝ) ^ k0 * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (ECDSAAdd.p : ℝ) := by
            exact_mod_cast hCD'_le
          have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
          linarith
        have hsqM : (2 * (2 : ℝ) ^ 256 / (4 : ℝ) ^ k0) ^ (F1.a - 2) ≤ Mh ^ 2 := by
          dsimp only [Mh]
          rw [div_pow, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          have h4k : (4 : ℝ) ^ (k0 * (F1.a - 2)) = (2 : ℝ) ^ ((F1.a - 2) * k0 * 2) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; congr 1; ring
          have h256 : 256 * (F1.a - 2) = 128 * (F1.a - 2) * 2 := by omega
          rw [h4k, h256]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_powHalfHi_sq (F1.a - 2)) (by positivity)) (by positivity)
        have hinv := F1.hinv _ _ (2 * (2 : ℝ) ^ 256 / (4 : ℝ) ^ k0) Mh hC'_R hD'_R (by positivity) hMh_pos hCD'_R hsqM
        have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
        have hF1 : (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) ≤
            2 * (2 : ℝ) ^ 256 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) * (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) := by
          have h := div_le_div_of_nonneg_right (show 2 * (ECDSAAdd.p : ℝ) ≤ 2 * (2 : ℝ) ^ 256 by linarith)
            (by positivity : 0 ≤ (2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))
          exact h.trans_eq (by ring)
        have hF2 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / (4 : ℝ) ^ k0 * (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) :=
          h1_le.trans_eq (by ring)
        have hcomb : (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 *
            (1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) *
              (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) := by
          linarith [show 2 * (2 : ℝ) ^ 256 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) * (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) +
              2 * (2 : ℝ) ^ 256 / (4 : ℝ) ^ k0 * (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) =
              2 * (2 : ℝ) ^ 256 * (1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) *
                (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) by ring]
        refine hcomb.trans ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_); ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := F1.hpos _ _ hC'_R hD'_R; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
    have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
        (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
          (fun p12 => (1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) p12.1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) *
            F1.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2)).sum ≤
        (1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) * (F1.phi 1 1 * F1.rho ^ m) := fun γ1 _ => by
      simp only [List.map_map, Function.comp_def]; rw [list_sum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Nat.cast_one] using sum_pathsAll_F F1.phi F1.rho F1.hrho_nn F1.hcontract m 1 1 (by omega) (by omega))
        (by positivity)
    have h2 := list_sum_map_le _ _ _ hinner
    have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) * (F1.phi 1 1 * F1.rho ^ m))).sum =
        (F1.phi 1 1 * F1.rho ^ m) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => 1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0)).sum := by
      rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
    rw [hpull, eo0_sum_eq (k0 - 1) (fun d0 => 1 / ((2 : ℝ) ^ k0 * (d0 : ℝ)) + 1 / (4 : ℝ) ^ k0)] at h2
    have hsumD0 : ∑ j ∈ Finset.range (2 ^ (k0 - 1)), (1 / ((2 : ℝ) ^ k0 * ((2 * j + 1 : Nat) : ℝ)) + 1 / (4 : ℝ) ^ k0) =
        (H_odd k0 + 1 / 2) / (2 : ℝ) ^ k0 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hA : ∑ j ∈ Finset.range (2 ^ (k0 - 1)), (1 : ℝ) / ((2 : ℝ) ^ k0 * ((2 * j + 1 : Nat) : ℝ)) =
          H_odd k0 / (2 : ℝ) ^ k0 := by
        unfold H_odd; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro _ _; ring
      have hB : ((2 ^ (k0 - 1) : Nat) : ℝ) * (1 / (4 : ℝ) ^ k0) = (1 / 2 : ℝ) / (2 : ℝ) ^ k0 := by
        have h4 : (4 : ℝ) ^ k0 = (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 := by rw [← mul_pow]; norm_num
        have h2k : (2 : ℝ) ^ k0 = 2 * ((2 ^ (k0 - 1) : Nat) : ℝ) := by push_cast; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [h4, h2k]; field_simp
      rw [hA, hB]; ring
    rw [hsumD0] at h2
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
    dsimp only [Mh]
    have hpk : (2 : ℝ) ^ ((F1.a - 1) * k0) = (2 : ℝ) ^ ((F1.a - 2) * k0) * (2 : ℝ) ^ k0 := by
      rw [← pow_add]; congr 1; have h1 : 1 ≤ F1.a := by have := F1.ha; omega
      have h2 : 2 ≤ F1.a := by have := F1.ha; omega
      zify [h1, h2]; ring
    rw [hpk]; ring
  -- S2
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((1 / B2.K) * opt2Sum k0 B2.fwd.a * (2 : ℝ) ^ (256 * (B2.fwd.a - 1)) / (2 : ℝ) ^ (B2.fwd.a * k0) *
        B2.fwd.phi 1 1 * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e) := by
    let SL2 : Nat → Finset Nat := fun j =>
      S2.filter (fun x => SkywalkNat.step^[S_step + j] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ ∧
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤ T0 * B2.qL ^ j)
    have hcov2 : S2 ⊆ (Finset.range (512 - S_step)).biUnion SL2 := by
      intro x hx
      have hnc3 : ¬ c3Pred x := (Finset.mem_filter.mp hx).2.2
      dsimp only [c3Pred] at hnc3; push_neg at hnc3
      obtain ⟨L, hL1, hL2, hterm, hle⟩ := hnc3
      exact Finset.mem_biUnion.mpr ⟨L - (S_step + 1), Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hx, by rwa [show S_step + (L - (S_step + 1)) = L - 1 by omega], hle⟩⟩
    have hsum2 : (S2.card : ℝ) ≤ ∑ j ∈ Finset.range (512 - S_step), ((SL2 j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    have hper_j : ∀ j ∈ Finset.range (512 - S_step),
        ((SL2 j).card : ℝ) ≤ (1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a / (2 : ℝ) ^ (B2.fwd.a * k0) *
          (T0 * B2.qL ^ j) * opt2Sum k0 B2.fwd.a * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) := by
      intro j _
      have hfib := card_le_list_sum_fiber (SL2 j) pairList (fun x => (g1 x, g2 x))
        (fun x hx => hpair_mem x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
      have hper_p : ∀ p12 ∈ pairList,
          (((SL2 j).filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
            ((1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a / (2 : ℝ) ^ (B2.fwd.a * k0) * (T0 * B2.qL ^ j)) *
              (((2 : ℝ) ^ k0 / ((runF (2, 1) p12.1).2 : ℝ) + 1) *
                (2 - ((runF (2, 1) p12.1).2 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a *
                B2.fwd.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2) := by
        rintro ⟨γ1, γ2⟩ hp12
        set F := (SL2 j).filter (fun x => (g1 x, g2 x) = (γ1, γ2))
        have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
        have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
        have hC'_R : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) := by exact_mod_cast hpos'.1
        have hD'_R : (0 : ℝ) < ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hpos'.2
        have hD0_R : (0 : ℝ) < ((runF (2, 1) γ1).2 : ℝ) := by exact_mod_cast hpos1.2
        obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
        obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
        have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
        have hγ2_len : γ2.length = m := (mem_pathsOf.mp ((Prod.mk.inj heqp).2 ▸ hγ2'')).1
        obtain ⟨hγ1_len, hC1, hD1_lt⟩ := hEO_props γ1 hγ1_mem
        have h2sub_nn : 0 ≤ 2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 := by
          have : ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hD1_lt.le)
          linarith
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0_SL2 := (Finset.mem_filter.mp hx0).1
          have hx0_S2 := (Finset.mem_filter.mp hx0_SL2).1
          have hx0_Sk := (Finset.mem_filter.mp hx0_S2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0_S2).2.1
          have hpsi_le := (Finset.mem_filter.mp hx0_SL2).2.2
          have hp0 := (Finset.mem_filter.mp hx0).2
          have hf0 := hx_facts x0 hx0_Sk
          have hCD'_gt : 2 * ECDSAAdd.p < 4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 := by
            dsimp only [c1Pred] at hnc1; rw [(Prod.mk.inj hp0).2] at hnc1; omega
          have hcF := forward_opt2_fiber_card F k0 m (by omega) γ1 γ2 hγ1_len hγ2_len hC1 hD1_lt
            (fun x hx => by
              have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
              have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
              exact ⟨hf.1, hf.2.1, by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1, hf.2.2.2.2.2.2.1⟩)
          have hF_le : (F.card : ℝ) ≤ (2 : ℝ) ^ k0 / ((runF (2, 1) γ1).2 : ℝ) + 1 := by
            have h1 : 2 * (ECDSAAdd.p : ℝ) ≤ (4 : ℝ) ^ k0 * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) := by
              exact_mod_cast hCD'_gt.le
            have h2 : (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) ≤
                (2 : ℝ) ^ k0 / ((runF (2, 1) γ1).2 : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hD0_R]
              have h4 : (4 : ℝ) ^ k0 = (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 := by rw [← mul_pow]; norm_num
              have := mul_le_mul_of_nonneg_right h1 hD0_R.le; rw [h4] at this; linarith
            linarith
          have hval2 := SkywalkNat.iter_valid (2 * k0) (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
          have hval_t := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
          have hB2 := runB_traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m hval2.1 hval2.2.1
            (fun i hi => by rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (show i + 2 * k0 ≤ t by omega) (Nat.ne_of_gt hf0.2.2.1))
          have htr_g2 : traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m = γ2 := (Prod.mk.inj hp0).2
          rw [htr_g2, ← Function.iterate_add_apply, show m + 2 * k0 = t by omega] at hB2
          have hdot' := runF_runB_dot γ2 1 1 (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
          rw [hB2] at hdot'; simp only [one_mul] at hdot'
          have hlinR : ((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
              ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤
              (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 := by
            have heqR : ((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) =
                ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast hdot'
            rw [heqR, ← (Prod.mk.inj hp0).1]; exact hf0.2.2.2.2.2.2.2.1
          have hcoup := B2.hcoup _ _ _ _ hC'_R hD'_R (Nat.cast_pos.mpr hf0.2.2.1) (Nat.cast_pos.mpr hval_t.1)
          have hphiF_pos := B2.fwd.hpos _ _ hC'_R hD'_R; have hqpos := B2.hqL_pos; have hKpos := B2.hK_pos
          have h1 := hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_le hphiF_pos.le)
            (pow_le_pow_left₀ (by positivity) hlinR B2.fwd.a) (by positivity) (by positivity))
          have h2 : (1 : ℝ) ≤ (1 / B2.K) * (T0 * B2.qL ^ j) *
              ((2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0) ^ B2.fwd.a *
              B2.fwd.phi (runF (1, 1) γ2).1 (runF (1, 1) γ2).2 := by
            have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / B2.K)
            rw [one_div_mul_cancel hKpos.ne'] at hm; exact hm.trans_eq (by ring)
          have h3 := mul_le_mul hF_le h2 (by norm_num) (by positivity)
          rw [mul_one] at h3
          refine h3.trans_eq ?_
          rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k0 B2.fwd.a]; ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          have := B2.fwd.hpos _ _ hC'_R hD'_R; have := B2.hK_pos; have := B2.hqL_pos; positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper_p)
      rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
      have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
          (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
            (fun p12 => ((2 : ℝ) ^ k0 / ((runF (2, 1) p12.1).2 : ℝ) + 1) *
              (2 - ((runF (2, 1) p12.1).2 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a *
              B2.fwd.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2)).sum ≤
          (((2 : ℝ) ^ k0 / ((runF (2, 1) γ1).2 : ℝ) + 1) *
            (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a) * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) := fun γ1 hγ1 => by
        simp only [List.map_map, Function.comp_def]; rw [list_sum_mul_left]
        have hD1_lt := (hEO_props γ1 hγ1).2.2
        have hnn : 0 ≤ 2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 := by
          have : ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hD1_lt.le); linarith
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Nat.cast_one] using sum_pathsAll_F B2.fwd.phi B2.fwd.rho B2.fwd.hrho_nn B2.fwd.hcontract m 1 1 (by omega) (by omega))
          (by positivity)
      have h2 := list_sum_map_le _ _ _ hinner
      have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (((2 : ℝ) ^ k0 / ((runF (2, 1) γ1).2 : ℝ) + 1) *
          (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a) * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m))).sum =
          (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 =>
            ((2 : ℝ) ^ k0 / ((runF (2, 1) γ1).2 : ℝ) + 1) * (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a)).sum := by
        rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
      rw [hpull, eo0_sum_eq (k0 - 1) (fun d0 => ((2 : ℝ) ^ k0 / (d0 : ℝ) + 1) * (2 - (d0 : ℝ) / (2 : ℝ) ^ k0) ^ B2.fwd.a)] at h2
      have := B2.hK_pos; have := B2.hqL_pos
      refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
      simp only [opt2Sum]; ring
    have h1 := hsum2.trans (Finset.sum_le_sum hper_j)
    have hfact : ∑ j ∈ Finset.range (512 - S_step),
        (1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a / (2 : ℝ) ^ (B2.fwd.a * k0) *
          (T0 * B2.qL ^ j) * opt2Sum k0 B2.fwd.a * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) =
        ((1 / B2.K) * ((2 : ℝ) ^ 256) ^ B2.fwd.a / (2 : ℝ) ^ (B2.fwd.a * k0) * T0 * opt2Sum k0 B2.fwd.a *
          (B2.fwd.phi 1 1 * B2.fwd.rho ^ m)) * ∑ j ∈ Finset.range (512 - S_step), B2.qL ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [hfact] at h1
    have ho2_nn : 0 ≤ opt2Sum k0 B2.fwd.a := Finset.sum_nonneg (fun j hj => by
      have hjlt := Finset.mem_range.mp hj
      have hlt : 2 * j + 1 ≤ 2 ^ k0 := by
        rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
      have : ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
      exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
    have hg := geom_sum_le_inv B2.hqL_pos.le B2.hqL_lt1 (512 - S_step)
    have hphi11 := (B2.fwd.hpos 1 1 (by norm_num) (by norm_num)).le
    have hrF := pow_nonneg B2.fwd.hrho_nn m; have hK := B2.hK_pos
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    refine h2.trans_eq ?_
    dsimp only [T0]
    have hpow : ((2 : ℝ) ^ 256) ^ B2.fwd.a = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (256 * (B2.fwd.a - 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; have := B2.fwd.ha; omega
    rw [hpow]; ring
  -- S3: ¬ c1Pred (4^k0 * C' * D' > 2 * p) + C' u + D' v < 2*p / 2^k0 -> 2 * u * v < p -> 2*(p/(uv)+1) ≤ 3*2^256/(uv)!
  have hS3 := case3_card_bound_gen B2 S_step hS_le S3 (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) t ht T0 3 hT0 (by norm_num)
    (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.2.2)
    (fun x hx => by
      have hxSk := (Finset.mem_filter.mp hx).1
      have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2.1
      have hf := hx_facts x hxSk
      set γ2 := g2 x
      set u := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
      set v := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      have hval2 := SkywalkNat.iter_valid (2 * k0) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have hval_t := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have hB2 := runB_traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m hval2.1 hval2.2.1
        (fun i hi => by rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (show i + 2 * k0 ≤ t by omega) (Nat.ne_of_gt hf.2.2.1))
      rw [← Function.iterate_add_apply, show m + 2 * k0 = t by omega] at hB2
      have hdot' := runF_runB_dot γ2 1 1 u v; rw [hB2] at hdot'; simp only [one_mul] at hdot'
      have hCD'_gt : 2 * ECDSAAdd.p < 4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 := by change ¬ 4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 ≤ 2 * ECDSAAdd.p at hnc1; omega
      have hsum_lt := hf.2.2.2.2.2.2.1
      have h2uv : 2 * (u * v) < ECDSAAdd.p := by
        have h4 : 4 ^ k0 = 2 ^ k0 * 2 ^ k0 := by rw [← mul_pow]; rfl
        have hsq : 4 * ((runF (1, 1) γ2).1 * u) * ((runF (1, 1) γ2).2 * v) ≤
            ((runF (1, 1) γ2).1 * u + (runF (1, 1) γ2).2 * v) ^ 2 := by
          zify; nlinarith [sq_nonneg (((runF (1, 1) γ2).1 * u : ℤ) - ((runF (1, 1) γ2).2 * v : ℤ))]
        rw [hdot'] at hsq
        have hmul : 4 * (4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2) * (u * v) < 4 * ECDSAAdd.p * ECDSAAdd.p := by
          have hlt2 : (((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
              (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0) ^ 2 < (2 * ECDSAAdd.p) ^ 2 :=
            Nat.pow_lt_pow_left hsum_lt (by decide)
          have h1 : 4 * (4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2) * (u * v) =
              (4 * ((runF (1, 1) γ2).1 * u) * ((runF (1, 1) γ2).2 * v)) * (2 ^ k0 * 2 ^ k0) := by rw [h4]; ring
          have h2 : (((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
              (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0) ^ 2 =
              ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
                (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 * (2 ^ k0 * 2 ^ k0) := by ring
          have hm1 := Nat.mul_le_mul_right (2 ^ k0 * 2 ^ k0) hsq
          nlinarith
        nlinarith [p_pos, Nat.mul_pos hf.2.2.1 hval_t.1]
      have huv_pos : (0 : ℝ) < (u : ℝ) * (v : ℝ) := mul_pos (Nat.cast_pos.mpr hf.2.2.1) (Nat.cast_pos.mpr hval_t.1)
      have h1 : ((ECDSAAdd.p / (u * v) : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ)) := by
        simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := u * v))
      have h2 : (1 : ℝ) ≤ (ECDSAAdd.p : ℝ) / (2 * ((u : ℝ) * (v : ℝ))) := by
        rw [one_le_div (by positivity)]; exact_mod_cast h2uv.le
      have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
      have h3 : (ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ)) ≤ (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) :=
        div_le_div_of_nonneg_right hpR huv_pos.le
      have h4 : (ECDSAAdd.p : ℝ) / (2 * ((u : ℝ) * (v : ℝ))) = (1 / 2 : ℝ) * ((ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ))) := by ring
      linarith [show (3 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) = 3 * ((2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ))) by ring])
    (fun x hx => (Finset.mem_filter.mp hx).2.2)
  have hS3' : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((3 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (2 * k0 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
    refine hS3.trans_eq ?_; dsimp only [T0, t]; field_simp
  have hadd := add_le_add (add_le_add hS1 hS2) hS3'
  rw [← mul_add, ← mul_add] at hadd
  exact hsplit.trans hadd

/-! ### 8. Tight `BadDrop` bound (`129/128` factor for `i + d ≤ 248`, `D2 = 0` for `i + d ≤ 255`, exact martingale) -/

theorem tail_k0_ge (K : Nat) :
    (((Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ K ∣ x)).card : ℝ) ≤ (2 : ℝ) ^ 256 / (2 : ℝ) ^ K := by
  set S := (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ K ∣ x)
  by_cases hK : K ≤ 256
  · have hinj : Set.InjOn (fun x => x / 2 ^ K) (S : Set Nat) := by
      intro a ha b hb heq; dsimp only at heq
      have ha' := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      rw [← ha', ← hb', heq]
    have hpow : 2 ^ 256 = 2 ^ (256 - K) * 2 ^ K := by rw [← pow_add, show 256 - K + K = 256 by omega]
    have h2K : 0 < 2 ^ K := Nat.two_pow_pos K
    generalize hM : (2 ^ (256 - K) : Nat) = M at hpow
    have hmap : Set.MapsTo (fun x => x / 2 ^ K) (S : Set Nat) (Finset.range M : Set Nat) := by
      intro x hx; rw [Finset.mem_coe, Finset.mem_range]
      have hxp : x < 2 ^ 256 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2.trans p_lt_256
      exact (Nat.div_lt_iff_lt_mul h2K).mpr (hpow ▸ hxp)
    have hc := Finset.card_le_card_of_injOn (fun x => x / 2 ^ K) hmap hinj
    rw [Finset.card_range, ← hM] at hc
    have hR : (S.card : ℝ) ≤ (2 : ℝ) ^ (256 - K) := by exact_mod_cast hc
    refine hR.trans_eq ?_
    rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ (256 - K) * (2 : ℝ) ^ K by rw [← pow_add, show 256 - K + K = 256 by omega]]
    field_simp
  · have hempty : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hmem := Finset.mem_filter.mp hx
      obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hmem.1
      have hle : 2 ^ K ≤ x := Nat.le_of_dvd hx0 hmem.2
      have h256 : 2 ^ 256 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      have := p_lt_256; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity

theorem skywalkNat_step_sum_le (z : SkywalkNat.State) (hv : z.v % 2 = 1) :
    (SkywalkNat.step z).u + (SkywalkNat.step z).v ≤ z.u + z.v := by
  unfold SkywalkNat.step; split_ifs with h0 h2 hge <;> (try dsimp only) <;> omega

theorem skywalkNat_iter_sum_le (x j i : Nat) (hji : j ≤ i) :
    (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
    (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v ≤
    (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
    (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji; clear hji
  induction d with
  | zero => simp
  | succ d ih =>
    have hval := SkywalkNat.iter_valid (j + d) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
    rw [show j + (d + 1) = (j + d) + 1 by omega, Function.iterate_succ_apply']
    exact (skywalkNat_step_sum_le _ hval.2.1).trans ih

def BadDrop (i d : Nat) : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x =>
    2 ^ (256 - d) ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
                    (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v)

def BadDropE (i d g : Nat) : Finset Nat :=
  (BadDrop i d).filter (fun x =>
    traceKinds (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)) g = List.replicate g StepKind.E)

def BadDrop_k0 (i d g k0 : Nat) : Finset Nat :=
  (BadDrop i d).filter (fun x => 2 ^ k0 ∣ x ∧ (x / 2 ^ k0) % 2 = 1 ∧
    traceKinds (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)) g = List.replicate g StepKind.E)

theorem inv_prod_le_phiF3_of_min {C D M : ℝ} (hC : 0 < C) (hD : 0 < D) (hm : min C D ≤ M) :
    1 / (C * D) ≤ M * phiF3 C D := by
  have hCD : C * D / (C + D) ≤ min C D := by
    rw [div_le_iff₀ (by positivity)]
    rcases le_total C D with hle | hle
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right hle]; nlinarith
  have hfl := phiF3_lower hC hD
  have hid : 1 / (C * D) = (C * D / (C + D)) * ((C + D) / (C ^ 2 * D ^ 2)) := by
    field_simp [hC.ne', hD.ne', (show 0 < C + D by positivity).ne']
  rw [hid]
  exact (mul_le_mul_of_nonneg_right (hCD.trans hm) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hfl (le_trans (by positivity) (hCD.trans hm)))

theorem min_le_of_dot {C D u v S B : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v)
    (hS : 0 < S) (hsum : S ≤ u + v) (hdot : C * u + D * v ≤ B) : min C D ≤ B / S := by
  rw [le_div_iff₀ hS]
  have h1 : min C D * (u + v) ≤ C * u + D * v := by
    linarith [mul_le_mul_of_nonneg_right (min_le_left C D) hu.le,
              mul_le_mul_of_nonneg_right (min_le_right C D) hv.le]
  exact (mul_le_mul_of_nonneg_left hsum (le_min hC.le hD.le)).trans (h1.trans hdot)

theorem badDrop_alive (i d : Nat) (hd : d ≤ 255) {x : Nat} (hx : x ∈ BadDrop i d) :
    0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := by
  have hmem := Finset.mem_filter.mp hx
  obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hmem.1
  by_contra hu0
  have hzu : (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := by omega
  have hval := SkywalkNat.iter_valid i (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have hcop := hval.2.2.trans (canonical_coprime_p hx0 hxp)
  rw [hzu, Nat.gcd_zero_left] at hcop
  have hpow2 : 2 ≤ 2 ^ (256 - d) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ 256 - d by omega)
  have hsum := hmem.2; omega


/-! ### 8a. E-step halving of `phiF3` and E-suffix restricted path sums -/

theorem phiF3_E_half {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : phiF3 (2 * C) D ≤ (1 / 2) * phiF3 C D := by
  have key : 0 ≤ 2 * P_F3 C D * (2 * C + D) ^ 21 * Q_F (2 * C) D - P_F3 (2 * C) D * (C + D) ^ 21 * Q_F C D := by
    have hid : 2 * P_F3 C D * (2 * C + D) ^ 21 * Q_F (2 * C) D - P_F3 (2 * C) D * (C + D) ^ 21 * Q_F C D =
      10000002 * D ^ 47 + 930000186 * C * D ^ 46 + 50268736332 * C ^ 2 * D ^ 45 +
      1693676550534 * C ^ 3 * D ^ 44 + 34472574872554 * C ^ 4 * D ^ 43 + 546416526669888 * C ^ 5 * D ^ 42 +
      6970424082731736 * C ^ 6 * D ^ 41 + 70448854246181562 * C ^ 7 * D ^ 40 +
      595752116881198702 * C ^ 8 * D ^ 39 + 4297337059968153294 * C ^ 9 * D ^ 38 +
      26645587430959778106 * C ^ 10 * D ^ 37 + 143656565282391934116 * C ^ 11 * D ^ 36 +
      680766666587146410662 * C ^ 12 * D ^ 35 + 2858145884816175170340 * C ^ 13 * D ^ 34 +
      10692225168776206859000 * C ^ 14 * D ^ 33 + 35797516772833605114294 * C ^ 15 * D ^ 32 +
      107678349713774211156966 * C ^ 16 * D ^ 31 + 292136050731735000684462 * C ^ 17 * D ^ 30 +
      717415758100513712232852 * C ^ 18 * D ^ 29 + 1598783134204872231655908 * C ^ 19 * D ^ 28 +
      3237721967214312211368610 * C ^ 20 * D ^ 27 + 5963275002989640645739770 * C ^ 21 * D ^ 26 +
      9999354689424111494343486 * C ^ 22 * D ^ 25 + 15285512697963019043447580 * C ^ 23 * D ^ 24 +
      21324257280436787400770160 * C ^ 24 * D ^ 23 + 27152531367771195061638468 * C ^ 25 * D ^ 22 +
      31526748965858828189937408 * C ^ 26 * D ^ 21 + 33331327751597866036084512 * C ^ 27 * D ^ 20 +
      32051100708023119792165536 * C ^ 28 * D ^ 19 + 28018384192520819168566464 * C ^ 29 * D ^ 18 +
      22254295714105859949583104 * C ^ 30 * D ^ 17 + 16025911163592445925008128 * C ^ 31 * D ^ 16 +
      10414475267900528545083904 * C ^ 32 * D ^ 15 + 6072212400039845542652928 * C ^ 33 * D ^ 14 +
      3166006250470042557571072 * C ^ 34 * D ^ 13 + 1476676158904296633741312 * C ^ 35 * D ^ 12 +
      614180266466360424022016 * C ^ 36 * D ^ 11 + 223935729166925372325888 * C ^ 37 * D ^ 10 +
      69996588383793417388032 * C ^ 38 * D ^ 9 + 18863506910814371315712 * C ^ 39 * D ^ 8 +
      4490274920440933384192 * C ^ 40 * D ^ 7 + 881214261370811056128 * C ^ 41 * D ^ 6 +
      126394197865879044096 * C ^ 42 * D ^ 5 + 16236275237910478848 * C ^ 43 * D ^ 4 +
      1675850437992906752 * C ^ 44 * D ^ 3 + 68424956148449280 * C ^ 45 * D ^ 2 +
      4331806111301632 * C ^ 46 * D := by
      unfold P_F3 Q_F; ring
    rw [hid]; positivity
  have hQ1 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQ2 : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  unfold phiF3
  rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hrw : P_F3 C D * (10000000 * (2 * C) ^ 2 * D ^ 2 * (2 * C + D) ^ 21 * Q_F (2 * C) D) -
      P_F3 (2 * C) D * (10000000 * C ^ 2 * D ^ 2 * (C + D) ^ 21 * Q_F C D * 2) =
      (20000000 * C ^ 2 * D ^ 2) * (2 * P_F3 C D * (2 * C + D) ^ 21 * Q_F (2 * C) D - P_F3 (2 * C) D * (C + D) ^ 21 * Q_F C D) := by ring
  have := mul_nonneg (show (0 : ℝ) ≤ 20000000 * C ^ 2 * D ^ 2 by positivity) key
  linarith

/-- `γ` ends with `g` copies of `E`. -/
def eSuf (g : Nat) (γ : List StepKind) : Prop := γ.drop (γ.length - g) = List.replicate g StepKind.E

theorem eSuf_cons {g : Nat} {k : StepKind} {γ : List StepKind} (hg : g ≤ γ.length) :
    eSuf g (k :: γ) ↔ eSuf g γ := by
  unfold eSuf
  rw [List.length_cons, show γ.length + 1 - g = (γ.length - g) + 1 by omega, List.drop_succ_cons]

theorem eSuf_cons_full {k : StepKind} {γ : List StepKind} :
    eSuf (γ.length + 1) (k :: γ) ↔ k = StepKind.E ∧ eSuf γ.length γ := by
  unfold eSuf
  simp [List.replicate_succ]

theorem eSuf_append {A R : List StepKind} (hR : R = List.replicate R.length StepKind.E) : eSuf R.length (A ++ R) := by
  unfold eSuf
  rw [List.length_append, Nat.add_sub_cancel, List.drop_left]; exact hR

theorem sum_pathsAll_F_suffix (Φ : ℝ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcontract : ∀ C D : ℝ, 0 < C → 0 < D → Φ (2 * C) D + Φ (2 * C) (C + D) + Φ (2 * D) (C + D) ≤ ρ * Φ C D)
    (hE : ∀ C D : ℝ, 0 < C → 0 < D → Φ (2 * C) D ≤ (1 / 2) * Φ C D)
    (n g C D : Nat) (hgn : g ≤ n) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then Φ (runF (C, D) γ).1 (runF (C, D) γ).2 else 0)).sum ≤
      Φ C D * ρ ^ (n - g) / (2 : ℝ) ^ g := by
  induction n generalizing C D g with
  | zero =>
    have hg0 : g = 0 := by omega
    subst hg0; simp [pathsOf, runF, eSuf]
  | succ n ih =>
    rw [pathsOf, list_sum_flatMap_real]
    simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.map_map, Function.comp_def, runF_cons, stepF]
    by_cases hgle : g ≤ n
    · have hlen : ∀ γ ∈ pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n, g ≤ γ.length := fun γ hγ => by rw [(mem_pathsOf.mp hγ).1]; exact hgle
      have hrw : ∀ (k : StepKind) (C' D' : Nat),
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf g (k :: γ) then Φ (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum =
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf g γ then Φ (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum := by
        intro k C' D'; congr 1; apply List.map_congr_left; intro γ hγ
        rw [if_congr (eSuf_cons (hlen γ hγ)) rfl rfl]
      rw [hrw, hrw, hrw]
      have hE' := ih g (2 * C) D hgle (by omega) hD
      have hO0 := ih g (2 * C) (C + D) hgle (by omega) (by omega)
      have hO1 := ih g (2 * D) (C + D) hgle (by omega) (by omega)
      have hc := hcontract (C : ℝ) (D : ℝ) (by exact_mod_cast hC) (by exact_mod_cast hD)
      have hpow : ρ ^ (n + 1 - g) = ρ * ρ ^ (n - g) := by rw [show n + 1 - g = (n - g) + 1 by omega, pow_succ']
      have h2g : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
      have hmul := mul_le_mul_of_nonneg_right hc (div_nonneg (pow_nonneg hρ (n - g)) h2g.le)
      calc _ ≤ Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ (n - g) / (2 : ℝ) ^ g +
              (Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ (n - g) / (2 : ℝ) ^ g +
               Φ ((2 * D : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ (n - g) / (2 : ℝ) ^ g) :=
            add_le_add hE' (add_le_add hO0 hO1)
        _ = (Φ (2 * (C : ℝ)) (D : ℝ) + Φ (2 * (C : ℝ)) ((C : ℝ) + (D : ℝ)) +
             Φ (2 * (D : ℝ)) ((C : ℝ) + (D : ℝ))) * (ρ ^ (n - g) / (2 : ℝ) ^ g) := by push_cast; ring
        _ ≤ (ρ * Φ C D) * (ρ ^ (n - g) / (2 : ℝ) ^ g) := hmul
        _ = Φ C D * ρ ^ (n + 1 - g) / (2 : ℝ) ^ g := by rw [hpow]; ring
    · have hg : g = n + 1 := by omega
      subst hg
      have hlen : ∀ γ ∈ pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n, γ.length = n := fun γ hγ => (mem_pathsOf.mp hγ).1
      have hrwE : ∀ (k : StepKind) (C' D' : Nat),
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf (n + 1) (k :: γ) then Φ (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum =
          if k = StepKind.E then ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf n γ then Φ (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum else 0 := by
        intro k C' D'
        split_ifs with hk
        · congr 1; apply List.map_congr_left; intro γ hγ
          have h := @eSuf_cons_full k γ; rw [hlen γ hγ] at h
          rw [if_congr (h.trans (and_iff_right hk)) rfl rfl]
        · rw [List.sum_eq_zero]; intro y hy
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hy
          have h := @eSuf_cons_full k γ; rw [hlen γ hγ] at h
          rw [if_neg (fun hh => hk (h.mp hh).1)]
      rw [hrwE, hrwE, hrwE]
      simp only [↓reduceIte, reduceCtorEq, add_zero]
      have h1 := ih n (2 * C) D le_rfl (by omega) hD
      rw [Nat.sub_self, pow_zero, mul_one] at h1
      have hh := hE (C : ℝ) (D : ℝ) (by exact_mod_cast hC) (by exact_mod_cast hD)
      rw [Nat.sub_self, pow_zero, mul_one]
      calc _ ≤ Φ ((2 * C : Nat) : ℝ) (D : ℝ) / (2 : ℝ) ^ n := h1
        _ = Φ (2 * (C : ℝ)) (D : ℝ) / (2 : ℝ) ^ n := by push_cast; ring
        _ ≤ ((1 / 2) * Φ C D) / (2 : ℝ) ^ n := div_le_div_of_nonneg_right hh (by positivity)
        _ = Φ C D / (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

/-- The `g` Skywalk steps ending at step `i` are all `E` steps. -/
def sufE (i g x : Nat) : Prop :=
  traceKinds (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)) g = List.replicate g StepKind.E

theorem eSuf_traceKinds (z : SkywalkNat.State) (n g : Nat) (hg : g ≤ n)
    (h : traceKinds (SkywalkNat.step^[n - g] z) g = List.replicate g StepKind.E) : eSuf g (traceKinds z n) := by
  have hsplit := traceKinds_add z (n - g) g
  rw [Nat.sub_add_cancel hg] at hsplit
  rw [hsplit]
  have := eSuf_append (A := traceKinds z (n - g)) (R := traceKinds (SkywalkNat.step^[n - g] z) g)
    (by rw [traceKinds_length, h])
  rwa [traceKinds_length] at this

theorem eSuf_of_sufE (x i g a : Nat) (ha : a + g ≤ i) (h : sufE i g x) :
    eSuf g (traceKinds (SkywalkNat.step^[a] (SkywalkNat.init x ECDSAAdd.p)) (i - a)) := by
  apply eSuf_traceKinds _ _ _ (by omega)
  rw [← Function.iterate_add_apply, show i - a - g + a = i - g by omega]; exact h

theorem skywalkNat_O_halves (z : SkywalkNat.State) (hu : z.u % 2 = 1) :
    2 * ((SkywalkNat.step z).u + (SkywalkNat.step z).v) ≤ z.u + z.v := by
  unfold SkywalkNat.step; split_ifs with h0 h2 hge <;> (try dsimp only) <;> omega

/-- Either the `g` steps after step `j` are all `E` steps, or the sum `u + v` at least halves over them. -/
theorem allE_or_halves (x j g : Nat) :
    traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) g = List.replicate g StepKind.E ∨
    2 * ((SkywalkNat.step^[j + g] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j + g] (SkywalkNat.init x ECDSAAdd.p)).v) ≤
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by
  induction g generalizing j with
  | zero => left; rfl
  | succ g ih =>
    have htr : traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (g + 1) =
        stepKind (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) ::
          traceKinds (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)) g := by
      rw [traceKinds, Function.iterate_succ_apply']
    have hmono := skywalkNat_iter_sum_le x (j + 1) (j + 1 + g) (by omega)
    have hmono1 := skywalkNat_iter_sum_le x j (j + 1) (by omega)
    rw [htr, show j + (g + 1) = j + 1 + g by omega]
    by_cases hk : stepKind (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) = StepKind.E
    · rcases ih (j + 1) with h | h
      · left; rw [hk, h]; rfl
      · right; omega
    · right
      have hu : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 := by
        by_contra hc; apply hk; unfold stepKind; rw [if_pos (by omega)]
      have hh := skywalkNat_O_halves _ hu
      have e : SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p) =
          SkywalkNat.step (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) := Function.iterate_succ_apply' _ _ _
      rw [← e] at hh
      omega


theorem sum_paths_suffix_le (f : Nat → Nat → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hf : ∀ C D : Nat, f (2 * C) D ≤ lam * f C D)
    (n g C D : Nat) (hgn : g ≤ n) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then f (runF (C, D) γ).1 (runF (C, D) γ).2 else 0)).sum ≤
      lam ^ g * ((pathsOf allKinds (n - g)).map (fun γ => f (runF (C, D) γ).1 (runF (C, D) γ).2)).sum := by
  induction n generalizing C D g with
  | zero =>
    have hg0 : g = 0 := by omega
    subst hg0; simp [pathsOf, runF, eSuf]
  | succ n ih =>
    by_cases hgle : g ≤ n
    · rw [show n + 1 - g = (n - g) + 1 by omega, pathsOf, pathsOf, list_sum_flatMap_real, list_sum_flatMap_real]
      simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.map_map, Function.comp_def, runF_cons, stepF]
      have hlen : ∀ γ ∈ pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n, g ≤ γ.length := fun γ hγ => by
        rw [(mem_pathsOf.mp hγ).1]; exact hgle
      have hrw : ∀ (k : StepKind) (C' D' : Nat),
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf g (k :: γ) then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum =
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf g γ then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum := by
        intro k C' D'; congr 1; apply List.map_congr_left; intro γ hγ
        rw [if_congr (eSuf_cons (hlen γ hγ)) rfl rfl]
      rw [hrw, hrw, hrw]
      have h1 := ih g (2 * C) D hgle
      have h2 := ih g (2 * C) (C + D) hgle
      have h3 := ih g (2 * D) (C + D) hgle
      simp only [allKinds] at h1 h2 h3
      have := add_le_add h1 (add_le_add h2 h3)
      calc _ ≤ _ := this
        _ = _ := by ring
    · have hg : g = n + 1 := by omega
      subst hg
      rw [Nat.sub_self, show pathsOf allKinds (n + 1) = allKinds.flatMap (fun k => (pathsOf allKinds n).map (k :: ·)) from by rw [pathsOf],
        list_sum_flatMap_real]
      simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.map_map, Function.comp_def, runF_cons, stepF]
      have hlen : ∀ γ ∈ pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n, γ.length = n := fun γ hγ => (mem_pathsOf.mp hγ).1
      have hrwE : ∀ (k : StepKind) (C' D' : Nat),
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf (n + 1) (k :: γ) then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum =
          if k = StepKind.E then ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf n γ then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum else 0 := by
        intro k C' D'
        split_ifs with hk
        · congr 1; apply List.map_congr_left; intro γ hγ
          have h := @eSuf_cons_full k γ; rw [hlen γ hγ] at h
          rw [if_congr (h.trans (and_iff_right hk)) rfl rfl]
        · rw [List.sum_eq_zero]; intro y hy
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hy
          have h := @eSuf_cons_full k γ; rw [hlen γ hγ] at h
          rw [if_neg (fun hh => hk (h.mp hh).1)]
      rw [hrwE, hrwE, hrwE]
      simp only [↓reduceIte, reduceCtorEq, add_zero]
      have h1 := ih n (2 * C) D le_rfl
      rw [Nat.sub_self] at h1
      simp only [allKinds] at h1
      simp only [pathsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, runF] at h1 ⊢
      calc _ ≤ lam ^ n * f (2 * C) D := h1
        _ ≤ lam ^ n * (lam * f C D) := mul_le_mul_of_nonneg_left (hf C D) (pow_nonneg hlam n)
        _ = lam ^ (n + 1) * f C D := by ring

theorem sum_paths_suffix_invCSq (n g C D : Nat) (hgn : g ≤ n) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then 1 / ((runF (C, D) γ).1 : ℝ) ^ 2 else 0)).sum ≤
      (1 / 4 : ℝ) ^ g * (1 / (C : ℝ) ^ 2 + 1 / (2 * (D : ℝ) ^ 2) + ((n - g : Nat) : ℝ) / (4 * (C : ℝ) * (D : ℝ))) := by
  have h := sum_paths_suffix_le (fun C _ => 1 / (C : ℝ) ^ 2) (1 / 4) (by norm_num)
    (fun C _ => by push_cast; rw [mul_pow]; norm_num; ring_nf; exact le_refl _) n g C D hgn
  exact h.trans (mul_le_mul_of_nonneg_left (sum_pathsAll_invCSq (n - g) C D hC hD) (by positivity))

theorem sum_paths_suffix_invDSq (n g C D : Nat) (hgn : g ≤ n) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then 1 / ((runF (C, D) γ).2 : ℝ) ^ 2 else 0)).sum ≤
      1 / (D : ℝ) ^ 2 + ((n - g : Nat) : ℝ) / (2 * (C : ℝ) * (D : ℝ)) := by
  have h := sum_paths_suffix_le (fun _ D => 1 / (D : ℝ) ^ 2) 1 (by norm_num)
    (fun _ _ => by simp) n g C D hgn
  rw [one_pow, one_mul] at h
  exact h.trans (sum_pathsAll_invDSq (n - g) C D hC hD)


theorem badDrop_k0_zero_bound (i d t g : Nat) (hi1 : 1 ≤ i) (hd : d ≤ 255) (hg : g + 1 ≤ i) :
    ((BadDrop_k0 i d g 0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * phiF3 2 1 * rhoF3 ^ (i - 1 - g) / (2 : ℝ) ^ g) +
      (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((3 / 4 + ((i - g : Nat) : ℝ) / 8) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 4)))) := by
  set S0 := BadDrop_k0 i d g 0
  let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (i - 1)
  let c1Pred : Nat → Prop := fun x =>
    let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) i
    2 ^ t * ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) ≤ ECDSAAdd.p
  set D1 := S0.filter c1Pred
  set D2 := S0.filter (fun x => ¬ c1Pred x)
  have hsplit : (S0.card : ℝ) ≤ (D1.card : ℝ) + (D2.card : ℝ) := by
    have hsub : S0 ⊆ D1 ∪ D2 := fun x hx => by
      by_cases h : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have htr_fact : ∀ x ∈ S0, traceKinds (SkywalkNat.init x ECDSAAdd.p) i = .O1 :: f1 x ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := by
    intro x hx
    have hxD := (Finset.mem_filter.mp hx).1
    obtain ⟨_, hxp⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hxD).1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) (Finset.mem_filter.mp hx).2.2.1 hxp
    have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 (i - 1)
    rw [show 1 + (i - 1) = i by omega, htr1] at h1
    exact ⟨by simpa only [List.replicate_zero, List.nil_append, List.cons_append] using h1, badDrop_alive i d hd hxD⟩
  -- Shared geometric facts on a nonempty fiber `F ⊆ S0` with `f1 x = γ`
  have hgeom : ∀ (γ : List StepKind), γ.length = i - 1 → ∀ x0 ∈ S0, f1 x0 = γ →
      min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d ∧
      (runF (2, 1) γ).1 * (runF (2, 1) γ).2 ≤ 2 ^ (i + d) := by
    intro γ hγl x0 hx0 hfx0
    have hx0D := (Finset.mem_filter.mp hx0).1
    have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
    have htf := htr_fact x0 hx0
    have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i = .O1 :: γ := by rw [htf.1, hfx0]
    have hval0 := SkywalkNat.iter_valid i (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i p_pos p_odd
      (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt htf.2))
    rw [htr0] at hB0
    have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
      (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v
    rw [hB0] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
    have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
    rw [hF_eq] at hdot0
    have hdotR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
      exact_mod_cast hdot0.le.trans p_lt_256.le
    have hsumR : (2 : ℝ) ^ (256 - d) ≤ ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx0D).2
    have hmin : min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d := by
      have h := min_le_of_dot (by exact_mod_cast hpos.1) (by exact_mod_cast hpos.2)
        (by exact_mod_cast htf.2) (by exact_mod_cast hval0.1) (by positivity) hsumR hdotR
      refine h.trans_eq ?_
      rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ d * (2 : ℝ) ^ (256 - d) by rw [← pow_add, show d + (256 - d) = 256 by omega]]
      field_simp
    have hmin_nat : min (runF (2, 1) γ).1 (runF (2, 1) γ).2 ≤ 2 ^ d := by
      have : ((min (runF (2, 1) γ).1 (runF (2, 1) γ).2 : Nat) : ℝ) ≤ (2 : ℝ) ^ d := by simpa only [Nat.cast_min] using hmin
      exact_mod_cast this
    have hmax_nat : max (runF (2, 1) γ).1 (runF (2, 1) γ).2 ≤ 2 ^ i := by
      have h := runF_max_le γ 2 1
      rw [hγl, show max 2 1 = 2 by decide, ← pow_succ, Nat.sub_add_cancel hi1] at h; exact h
    have hprod : (runF (2, 1) γ).1 * (runF (2, 1) γ).2 ≤ 2 ^ (i + d) := by
      have hm : (runF (2, 1) γ).1 * (runF (2, 1) γ).2 = min (runF (2, 1) γ).1 (runF (2, 1) γ).2 * max (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
        rcases le_total (runF (2, 1) γ).1 (runF (2, 1) γ).2 with h | h <;> simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, mul_comm]
      rw [hm, pow_add, mul_comm (2 ^ i) (2 ^ d)]
      exact Nat.mul_le_mul hmin_nat hmax_nat
    exact ⟨hmin, hprod⟩
  -- Bound D1
  have hD1 : (D1.card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * phiF3 2 1 * rhoF3 ^ (i - 1 - g) / (2 : ℝ) ^ g) := by
    have hfib := card_le_list_sum_fiber D1 (pathsOf allKinds (i - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    set fac : ℝ := 1 + 1 / (2 : ℝ) ^ t
    have hfac_pos : 0 < fac := by dsimp [fac]; positivity
    have hper : ∀ γ ∈ pathsOf allKinds (i - 1),
        ((D1.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (2 : ℝ) ^ 256 * (fac * (2 : ℝ) ^ d) *
            (if eSuf g γ then phiF3 (runF (2, 1) γ).1 (runF (2, 1) γ).2 else 0) := by
      intro γ hγ
      set F := D1.filter (fun x => f1 x = γ)
      have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
      have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
      have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0D1 := (Finset.mem_filter.mp hx0).1
        have hx0S0 := (Finset.mem_filter.mp hx0D1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0D1).2
        have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
        have hsE : eSuf g γ := by
          rw [← hfx0]; exact eSuf_of_sufE x0 i g 1 (by omega) (Finset.mem_filter.mp hx0S0).2.2.2
        rw [if_pos hsE]
        obtain ⟨hmin, hprod⟩ := hgeom γ (mem_pathsOf.mp hγ).1 x0 hx0S0 hfx0
        have hCD_le : 2 ^ t * ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) ≤ ECDSAAdd.p := by
          dsimp only [c1Pred] at hc1_0; rwa [(htr_fact x0 hx0S0).1, hfx0] at hc1_0
        have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        have hcF := forward_prefix_fiber_card F
          (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1)
          i (.O1 :: γ)
          (fun x hx => by
            have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have htf := htr_fact x hxS0; exact ⟨by rw [htf.1, (Finset.mem_filter.mp hx).2], htf.2⟩)
          hpos.1 hpos.2 hcop
        have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
        rw [hF_eq] at hcF
        have hdiv : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) + 1 : Nat) : ℝ) ≤
            fac * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
          have h1 : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) : Nat) : ℝ) ≤
              (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
            simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := (runF (2, 1) γ).1 * (runF (2, 1) γ).2))
          have h3 : (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) ≤
              (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
          have hCDR : (2 : ℝ) ^ t * (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) ≤ (ECDSAAdd.p : ℝ) := by
            exact_mod_cast hCD_le
          have h2 : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ t) * ((ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by
            rw [div_mul_div_comm, one_mul, one_le_div (by positivity)]; exact hCDR
          have h5 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ t := by positivity
          have h6 := mul_le_mul_of_nonneg_left h3 h5
          dsimp only [fac]; push_cast
          have h4 : (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) =
              (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) +
                1 / (2 : ℝ) ^ t * ((2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by ring
          rw [h4]; linarith
        have hinv := inv_prod_le_phiF3_of_min hC_R hD_R hmin
        have hcardR : (F.card : ℝ) ≤ fac * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
          (Nat.cast_le.mpr hcF).trans hdiv
        calc (F.card : ℝ) ≤ fac * (2 : ℝ) ^ 256 * (1 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by
              linarith [show fac * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) =
                  fac * (2 : ℝ) ^ 256 * (1 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) by ring]
          _ ≤ fac * (2 : ℝ) ^ 256 * ((2 : ℝ) ^ d * phiF3 (runF (2, 1) γ).1 (runF (2, 1) γ).2) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (2 : ℝ) ^ 256 * (fac * (2 : ℝ) ^ d) * phiF3 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := phiF3_pos hC_R hD_R; split_ifs <;> positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (sum_pathsAll_F_suffix phiF3 rhoF3 (by unfold rhoF3; norm_num) (fun _ _ hC hD => phiF3_contract hC hD)
        (fun _ _ hC hD => phiF3_E_half hC hD) (i - 1) g 2 1 (by omega) (by omega) (by omega))
      (by positivity))
    refine h2.trans_eq ?_; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
  -- Bound D2
  have hD2 : (D2.card : ℝ) ≤ (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((3 / 4 + ((i - g : Nat) : ℝ) / 8) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 4)))) := by
    split_ifs with h255
    · have hempty : D2 = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxS0 := (Finset.mem_filter.mp hx).1
        have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2
        have hprod := (hgeom (f1 x) (traceKinds_length _ _) x hxS0 rfl).2
        have hle255 : 2 ^ t * 2 ^ (i + d) ≤ 2 ^ 255 := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hp255 := p_gt_255
        apply hnc1; dsimp only [c1Pred]; rw [(htr_fact x hxS0).1]
        change 2 ^ t * ((runF (2, 1) (f1 x)).1 * (runF (2, 1) (f1 x)).2) ≤ ECDSAAdd.p
        exact (Nat.mul_le_mul_left (2 ^ t) hprod).trans (hle255.trans hp255.le)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    · have hfib := card_le_list_sum_fiber D2 (pathsOf allKinds (i - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
      have hper : ∀ γ ∈ pathsOf allKinds (i - 1),
          ((D2.filter (fun x => f1 x = γ)).card : ℝ) ≤
            ((2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) * ((if eSuf g γ then 1 / ((runF (2, 1) γ).1 : ℝ) ^ 2 else 0) +
              (if eSuf g γ then 1 / ((runF (2, 1) γ).2 : ℝ) ^ 2 else 0)) := by
        intro γ hγ
        set F := D2.filter (fun x => f1 x = γ)
        have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
        have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
        have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0D2 := (Finset.mem_filter.mp hx0).1
          have hx0S0 := (Finset.mem_filter.mp hx0D2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0D2).2
          have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
          have hsE : eSuf g γ := by
            rw [← hfx0]; exact eSuf_of_sufE x0 i g 1 (by omega) (Finset.mem_filter.mp hx0S0).2.2.2
          rw [if_pos hsE, if_pos hsE]
          have hmin := (hgeom γ (mem_pathsOf.mp hγ).1 x0 hx0S0 hfx0).1
          have hCD_gt : ECDSAAdd.p < 2 ^ t * ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) := by
            dsimp only [c1Pred] at hnc1; rw [(htr_fact x0 hx0S0).1, hfx0] at hnc1
            change ¬ 2 ^ t * ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) ≤ ECDSAAdd.p at hnc1; omega
          have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
          have hcF := forward_prefix_fiber_card F
            (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1)
            i (.O1 :: γ)
            (fun x hx => by
              have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
              have htf := htr_fact x hxS0; exact ⟨by rw [htf.1, (Finset.mem_filter.mp hx).2], htf.2⟩)
            hpos.1 hpos.2 hcop
          have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
          rw [hF_eq] at hcF
          have hq : ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) < 2 ^ t :=
            (Nat.div_lt_iff_lt_mul (Nat.mul_pos hpos.1 hpos.2)).mpr hCD_gt
          have hc1 : (F.card : ℝ) ≤ (2 : ℝ) ^ t := by
            have : F.card ≤ 2 ^ t := by omega
            exact_mod_cast this
          have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) * (1 / ((runF (2, 1) γ).1 : ℝ) ^ 2 + 1 / ((runF (2, 1) γ).2 : ℝ) ^ 2) := by
            have hsq : (min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (2 * d) := by
              have h := pow_le_pow_left₀ (le_min hC_R.le hD_R.le) hmin 2
              exact h.trans_eq (by rw [← pow_mul, mul_comm])
            rcases le_total ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) with hle | hle
            · rw [min_eq_left hle] at hsq
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) / ((runF (2, 1) γ).1 : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hsq
              have : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * d) * (1 / ((runF (2, 1) γ).2 : ℝ) ^ 2) := by positivity
              linarith [show (2 : ℝ) ^ (2 * d) / ((runF (2, 1) γ).1 : ℝ) ^ 2 = (2 : ℝ) ^ (2 * d) * (1 / ((runF (2, 1) γ).1 : ℝ) ^ 2) by ring]
            · rw [min_eq_right hle] at hsq
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) / ((runF (2, 1) γ).2 : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hsq
              have : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * d) * (1 / ((runF (2, 1) γ).1 : ℝ) ^ 2) := by positivity
              linarith [show (2 : ℝ) ^ (2 * d) / ((runF (2, 1) γ).2 : ℝ) ^ 2 = (2 : ℝ) ^ (2 * d) * (1 / ((runF (2, 1) γ).2 : ℝ) ^ 2) by ring]
          calc (F.card : ℝ) ≤ (2 : ℝ) ^ t * 1 := by rw [mul_one]; exact hc1
            _ ≤ (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (1 / ((runF (2, 1) γ).1 : ℝ) ^ 2 + 1 / ((runF (2, 1) γ).2 : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left h1le (by positivity)
            _ = ((2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) * (1 / ((runF (2, 1) γ).1 : ℝ) ^ 2 + 1 / ((runF (2, 1) γ).2 : ℝ) ^ 2) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; split_ifs <;> positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
      rw [list_sum_mul_left, list_sum_add_real] at h1
      have hC := sum_paths_suffix_invCSq (i - 1) g 2 1 (by omega) (by omega) (by omega)
      have hD := sum_paths_suffix_invDSq (i - 1) g 2 1 (by omega) (by omega) (by omega)
      have hiR : ((i - 1 - g : Nat) : ℝ) ≤ ((i - g : Nat) : ℝ) := by exact_mod_cast (show i - 1 - g ≤ i - g by omega)
      have h4g : (0 : ℝ) < (4 : ℝ) ^ g := by positivity
      have hsum_le : ((pathsOf allKinds (i - 1)).map (fun γ => if eSuf g γ then 1 / ((runF (2, 1) γ).1 : ℝ) ^ 2 else 0)).sum +
          ((pathsOf allKinds (i - 1)).map (fun γ => if eSuf g γ then 1 / ((runF (2, 1) γ).2 : ℝ) ^ 2 else 0)).sum ≤
          (3 / 4 + ((i - g : Nat) : ℝ) / 8) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 4) := by
        push_cast at hC hD
        have e1 : (1 / 4 : ℝ) ^ g * (1 / 2 ^ 2 + 1 / (2 * 1 ^ 2) + ((i - 1 - g : Nat) : ℝ) / (4 * 2 * 1)) =
            (3 / 4 + ((i - 1 - g : Nat) : ℝ) / 8) / (4 : ℝ) ^ g := by
          rw [one_div_pow]; field_simp; ring
        have e2 : (3 / 4 + ((i - 1 - g : Nat) : ℝ) / 8) / (4 : ℝ) ^ g ≤ (3 / 4 + ((i - g : Nat) : ℝ) / 8) / (4 : ℝ) ^ g :=
          div_le_div_of_nonneg_right (by linarith) h4g.le
        have e3 : 1 / (1 : ℝ) ^ 2 + ((i - 1 - g : Nat) : ℝ) / (2 * 2 * 1) ≤ 1 + ((i - g : Nat) : ℝ) / 4 := by
          norm_num; linarith
        linarith
      exact (h1.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))).trans_eq (by ring)
  exact hsplit.trans (add_le_add hD1 hD2)

theorem badDrop_k0_one_reduce (i d g : Nat) (hi1 : 1 ≤ i) (hg : g + 1 ≤ i) :
    (BadDrop_k0 i d g 1).card ≤ (BadDrop_k0 (i - 1) d g 0).card := by
  have hinj : Set.InjOn (fun x => x / 2) (BadDrop_k0 i d g 1 : Set Nat) := by
    intro a ha b hb heq
    have ha2 : 2 ∣ a := by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
    have hb2 : 2 ∣ b := by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
    dsimp only at heq; omega
  have hmap : Set.MapsTo (fun x => x / 2) (BadDrop_k0 i d g 1 : Set Nat) (BadDrop_k0 (i - 1) d g 0 : Set Nat) := by
    intro x hx
    have hmem := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    have h2dvd : 2 ∣ x := by simpa using hmem.2.1
    have h2mod : x % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
    have hxge2 : 2 ≤ x := Nat.le_of_dvd hx0 h2dvd
    have hodd : (x / 2) % 2 = 1 := by simpa using hmem.2.2.1
    have hstep1 : SkywalkNat.step (SkywalkNat.init x ECDSAAdd.p) = SkywalkNat.init (x / 2) ECDSAAdd.p := by
      unfold SkywalkNat.step SkywalkNat.init; dsimp only; rw [if_neg (by omega), if_pos (by omega)]
    have hiter : SkywalkNat.step^[i - 1] (SkywalkNat.init (x / 2) ECDSAAdd.p) =
        SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p) := by
      rw [← hstep1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hi1]
    rw [Finset.mem_coe]; dsimp only
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by rw [hiter]; exact hbad.2⟩,
      by simp, by simpa using hodd, by
        have hs := hmem.2.2.2
        have hit : SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p) =
            SkywalkNat.step^[i - 1 - g] (SkywalkNat.init (x / 2) ECDSAAdd.p) := by
          rw [← hstep1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, show i - 1 - g + 1 = i - g by omega]
        rw [← hit]; exact hs⟩
  exact Finset.card_le_card_of_injOn (fun x => x / 2) hmap hinj

theorem badDrop_k0_pos_bound (i d k0 t g : Nat) (hk0 : 2 ≤ k0) (h2k : 2 * k0 + g ≤ i) (hd : d ≤ 255) :
    ((BadDrop_k0 i d g k0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((4 * (1 + 1 / (2 : ℝ) ^ t)) * H_odd k0 * (2 : ℝ) ^ d / (4 : ℝ) ^ k0 *
        phiF3 1 1 * rhoF3 ^ (i - 2 * k0 - g) / (2 : ℝ) ^ g) +
      (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (2 / (2 : ℝ) ^ k0) * ((3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2)))) := by
  set Sk := BadDrop_k0 i d g k0
  set m : Nat := i - 2 * k0
  let pref : List StepKind := List.replicate k0 .E ++ [.O1]
  let g1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1)
  let g2 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m
  let c1Pred : Nat → Prop := fun x =>
    2 ^ t * (2 ^ k0 * (runF (2, 1) (g1 x)).2 * (runF (1, 1) (g2 x)).1 * (runF (1, 1) (g2 x)).2) ≤ 2 * ECDSAAdd.p
  set D1 := Sk.filter c1Pred
  set D2 := Sk.filter (fun x => ¬ c1Pred x)
  have hsplit : (Sk.card : ℝ) ≤ (D1.card : ℝ) + (D2.card : ℝ) := by
    have hsub : Sk ⊆ D1 ∪ D2 := fun x hx => by
      by_cases h : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hEO_props : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
      γ1.length = k0 - 1 ∧ (runF (2, 1) γ1).1 = 2 ^ k0 ∧ (runF (2, 1) γ1).2 < 2 ^ k0 := by
    intro γ1 hγ1
    have hlen1 := (mem_pathsOf.mp hγ1).1; have hEO1 := (mem_pathsOf.mp hγ1).2
    have hind : ∀ (l : List StepKind), (∀ k ∈ l, k ∈ eo0Kinds) →
        (runF (2, 1) l).1 = 2 ^ (l.length + 1) ∧ (runF (2, 1) l).2 < 2 ^ (l.length + 1) := by
      intro l hl
      induction l using List.reverseRecOn with
      | nil => simp [runF]
      | append_singleton l k ih =>
        obtain ⟨hCl, hDl⟩ := ih (fun x hx => hl x (List.mem_append_left _ hx))
        have hk : k ∈ eo0Kinds := hl k (List.mem_append_right _ List.mem_cons_self)
        rw [runF_append, runF_cons, runF_nil, List.length_append, List.length_singleton]
        simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> (simp only [stepF]; rw [hCl, pow_succ']; constructor <;> omega)
    have h := hind γ1 hEO1; rw [hlen1, Nat.sub_add_cancel (by omega)] at h; exact ⟨hlen1, h.1, h.2⟩
  have hx_facts : ∀ x ∈ Sk,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x ∧
      g1 x ∈ pathsOf eo0Kinds (k0 - 1) ∧
      g2 x ∈ pathsOf allKinds m ∧
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
       (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0 < 2 * ECDSAAdd.p := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hxD := hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hxD).1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x k0 hmem.2.1 hmem.2.2.1 hxp
    obtain ⟨hEO, _, _, hnat_lt, _⟩ := forced_eo0_phase x k0 (by omega) hmem.2.1 hmem.2.2.1 hxp
    have hu_i := badDrop_alive i d hd hxD
    have htr_2k : traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0) = pref ++ g1 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) (k0 - 1)
      rw [show (k0 + 1) + (k0 - 1) = 2 * k0 by omega, htr1] at h1; exact h1
    have htr_i : traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m
      rw [show 2 * k0 + m = i by omega, htr_2k] at h1; exact h1
    exact ⟨hx0, hxp, hu_i, htr_i, mem_pathsOf.mpr ⟨traceKinds_length _ _, hEO⟩, mem_pathsOf_all (traceKinds_length _ _), hnat_lt⟩
  let pairList : List (List StepKind × List StepKind) :=
    (pathsOf eo0Kinds (k0 - 1)).flatMap (fun γ1 => (pathsOf allKinds m).map (fun γ2 => (γ1, γ2)))
  have hpair_mem : ∀ x ∈ Sk, (g1 x, g2 x) ∈ pairList := fun x hx => by
    have hf := hx_facts x hx
    exact List.mem_flatMap.mpr ⟨g1 x, hf.2.2.2.2.1, List.mem_map.mpr ⟨g2 x, hf.2.2.2.2.2.1, rfl⟩⟩
  have hgeom : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1), ∀ γ2 ∈ pathsOf allKinds m,
      ∀ x0 ∈ Sk, g1 x0 = γ1 → g2 x0 = γ2 →
      min ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 ∧
      2 ^ k0 * (runF (2, 1) γ1).2 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 < 2 * 2 ^ (i + d - k0) := by
    intro γ1 hγ1 γ2 hγ2 x0 hx0 hg1 hg2
    have hf0 := hx_facts x0 hx0
    have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
    have hval2 := SkywalkNat.iter_valid (2 * k0) (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hval_i := SkywalkNat.iter_valid i (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hB2 := runB_traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m hval2.1 hval2.2.1
      (fun j hj => by rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (show j + 2 * k0 ≤ i by omega) (Nat.ne_of_gt hf0.2.2.1))
    rw [← Function.iterate_add_apply, show m + 2 * k0 = i by omega] at hB2
    have htr_g2 : traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m = γ2 := hg2
    rw [htr_g2] at hB2
    have hdot' := runF_runB_dot γ2 1 1 (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v
    rw [hB2] at hdot'; simp only [one_mul] at hdot'
    have hdotR : ((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤
        2 * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 := by
      have h1 : (((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
          ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) * (2 : ℝ) ^ k0 ≤
          2 * (2 : ℝ) ^ 256 := by
        have hlt : ((runF (1, 1) γ2).1 * (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u +
            (runF (1, 1) γ2).2 * (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v) * 2 ^ k0 ≤ 2 * 2 ^ 256 := by
          rw [hdot']; have := p_lt_256; linarith [hf0.2.2.2.2.2.2]
        exact_mod_cast hlt
      exact (le_div_iff₀ (by positivity)).mpr h1
    have hsumR : (2 : ℝ) ^ (256 - d) ≤ ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hx0).1).2
    have hmin : min ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 := by
      have h := min_le_of_dot (by exact_mod_cast hpos'.1) (by exact_mod_cast hpos'.2)
        (by exact_mod_cast hf0.2.2.1) (by exact_mod_cast hval_i.1) (by positivity) hsumR hdotR
      refine h.trans_eq ?_
      rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ d * (2 : ℝ) ^ (256 - d) by rw [← pow_add, show d + (256 - d) = 256 by omega]]
      field_simp
    have hD0_lt := (hEO_props γ1 hγ1).2.2
    have hmax_nat : max (runF (1, 1) γ2).1 (runF (1, 1) γ2).2 ≤ 2 ^ m := by
      have h := runF_max_le γ2 1 1; rw [(mem_pathsOf.mp hγ2).1] at h; simpa using h
    have hprodR : ((2 ^ k0 * (runF (2, 1) γ1).2 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 : Nat) : ℝ) <
        ((2 * 2 ^ (i + d - k0) : Nat) : ℝ) := by
      have hCD'_eq : ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) =
          min ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) * max ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) := by
        rcases le_total ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) with h | h <;>
          simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, mul_comm]
      have hmaxR : max ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) ≤ (2 : ℝ) ^ m := by
        have : ((max (runF (1, 1) γ2).1 (runF (1, 1) γ2).2 : Nat) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hmax_nat
        simpa only [Nat.cast_max] using this
      have hD0R : ((runF (2, 1) γ1).2 : ℝ) < (2 : ℝ) ^ k0 := by exact_mod_cast hD0_lt
      have hCD'_le : ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) ≤ (2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) * (2 : ℝ) ^ m := by
        rw [hCD'_eq]; exact mul_le_mul hmin hmaxR (by positivity) (by positivity)
      have h1 : (2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) <
          (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 * ((2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) * (2 : ℝ) ^ m) := by
        have hpos_cd : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) := mul_pos (Nat.cast_pos.mpr hpos'.1) (Nat.cast_pos.mpr hpos'.2)
        calc (2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))
            < (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 * (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) := by
              exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hD0R (by positivity)) hpos_cd
          _ ≤ (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 * ((2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) * (2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hCD'_le (by positivity)
      have h2 : (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 * ((2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) * (2 : ℝ) ^ m) =
          2 * (2 : ℝ) ^ (i + d - k0) := by
        have hpow : (2 : ℝ) ^ k0 * (2 : ℝ) ^ d * (2 : ℝ) ^ m = (2 : ℝ) ^ (i + d - k0) := by
          rw [← pow_add, ← pow_add]; congr 1; dsimp [m]; omega
        rw [← hpow]; field_simp
      push_cast; linarith
    exact ⟨hmin, by exact_mod_cast hprodR⟩
  -- Bound D1
  have hD1 : (D1.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((4 * (1 + 1 / (2 : ℝ) ^ t)) * H_odd k0 * (2 : ℝ) ^ d / (4 : ℝ) ^ k0 * phiF3 1 1 * rhoF3 ^ (m - g) / (2 : ℝ) ^ g) := by
    have hfib := card_le_list_sum_fiber D1 pairList (fun x => (g1 x, g2 x))
      (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
    set fac2 : ℝ := 1 + 1 / (2 : ℝ) ^ t
    have hfac2_pos : 0 < fac2 := by dsimp [fac2]; positivity
    have hper : ∀ p12 ∈ pairList,
        ((D1.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
          ((2 : ℝ) ^ 256 * (4 * fac2 * (2 : ℝ) ^ d / (4 : ℝ) ^ k0)) *
            ((1 / ((runF (2, 1) p12.1).2 : ℝ)) *
              (if eSuf g p12.2 then phiF3 (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2 else 0)) := by
      rintro ⟨γ1, γ2⟩ hp12
      set F := D1.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
      have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      have hC'_R : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) := by exact_mod_cast hpos'.1
      have hD'_R : (0 : ℝ) < ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hpos'.2
      have hD0_R : (0 : ℝ) < ((runF (2, 1) γ1).2 : ℝ) := by exact_mod_cast hpos1.2
      obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
      obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
      have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
      have hγ2_mem : γ2 ∈ pathsOf allKinds m := (Prod.mk.inj heqp).2 ▸ hγ2''
      obtain ⟨hγ1_len, hC1, hD1_lt⟩ := hEO_props γ1 hγ1_mem
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0D1 := (Finset.mem_filter.mp hx0).1
        have hx0Sk := (Finset.mem_filter.mp hx0D1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0D1).2
        have hp0 := (Finset.mem_filter.mp hx0).2
        obtain ⟨hmin, hprod⟩ := hgeom γ1 hγ1_mem γ2 hγ2_mem x0 hx0Sk (Prod.mk.inj hp0).1 (Prod.mk.inj hp0).2
        have hsE : eSuf g γ2 := by
          rw [← (Prod.mk.inj hp0).2]
          exact eSuf_of_sufE x0 i g (2 * k0) (by omega) (Finset.mem_filter.mp hx0Sk).2.2.2
        rw [if_pos hsE]
        have hM_le : 2 ^ t * (2 ^ k0 * (runF (2, 1) γ1).2 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2) ≤ 2 * ECDSAAdd.p := by
          dsimp only [c1Pred] at hc1_0; rwa [(Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2] at hc1_0
        have hcF := forward_opt2_fiber_card F k0 m (by omega) γ1 γ2 hγ1_len (mem_pathsOf.mp hγ2_mem).1 hC1 hD1_lt
          (fun x hx => by
            have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
            have hi_eq : 2 * k0 + m = i := by omega
            exact ⟨hf.1, hf.2.1, by rw [hi_eq, hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], by rw [hi_eq]; exact hf.2.2.1, hf.2.2.2.2.2.2⟩)
        have hdiv : (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) + 1 ≤
            fac2 * (2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) := by
          have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
          have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) := by positivity
          have hle256 : (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) ≤
              (2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) hden_pos.le
          have hMR : (2 : ℝ) ^ t * ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) ≤
              2 * (ECDSAAdd.p : ℝ) := by exact_mod_cast hM_le
          have h1le : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ t) * ((2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) := by
            rw [div_mul_div_comm, one_mul, one_le_div (by positivity)]; exact hMR
          have h5 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ t := by positivity
          have h6 := mul_le_mul_of_nonneg_left hle256 h5
          dsimp only [fac2]
          have h4 : (1 + 1 / (2 : ℝ) ^ t) * (2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) =
              (2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) +
                1 / (2 : ℝ) ^ t * ((2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) := by ring
          rw [h4]; linarith
        have hinv := inv_prod_le_phiF3_of_min hC'_R hD'_R hmin
        have hcardR := hcF.trans hdiv
        have h4 : (4 : ℝ) ^ k0 = (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 := by rw [← mul_pow]; norm_num
        calc (F.card : ℝ) ≤ (fac2 * (2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ))) * (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) := by
              exact hcardR.trans_eq (by ring)
          _ ≤ (fac2 * (2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ))) * ((2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) * phiF3 (runF (1, 1) γ2).1 (runF (1, 1) γ2).2) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = ((2 : ℝ) ^ 256 * (4 * fac2 * (2 : ℝ) ^ d / (4 : ℝ) ^ k0)) * ((1 / ((runF (2, 1) γ1).2 : ℝ)) * phiF3 (runF (1, 1) γ2).1 (runF (1, 1) γ2).2) := by
              rw [h4]; ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := phiF3_pos hC'_R hD'_R; split_ifs <;> positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
    have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
        (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
          (fun p12 => (1 / ((runF (2, 1) p12.1).2 : ℝ)) *
            (if eSuf g p12.2 then phiF3 (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2 else 0))).sum ≤
        (1 / ((runF (2, 1) γ1).2 : ℝ)) * (phiF3 1 1 * rhoF3 ^ (m - g) / (2 : ℝ) ^ g) := fun γ1 _ => by
      simp only [List.map_map, Function.comp_def]; rw [list_sum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Nat.cast_one] using sum_pathsAll_F_suffix phiF3 rhoF3 (by unfold rhoF3; norm_num)
                (fun _ _ hC hD => phiF3_contract hC hD) (fun _ _ hC hD => phiF3_E_half hC hD) m g 1 1 (by omega) (by omega) (by omega))
        (by positivity)
    have h2 := list_sum_map_le _ _ _ hinner
    have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (1 / ((runF (2, 1) γ1).2 : ℝ)) * (phiF3 1 1 * rhoF3 ^ (m - g) / (2 : ℝ) ^ g))).sum =
        (phiF3 1 1 * rhoF3 ^ (m - g) / (2 : ℝ) ^ g) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => 1 / ((runF (2, 1) γ1).2 : ℝ))).sum := by
      rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
    rw [hpull, eo0_sum_eq (k0 - 1) (fun d0 => (1 : ℝ) / (d0 : ℝ))] at h2
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
    have h4f : 4 * fac2 = (4 * (1 + 1 / (2 : ℝ) ^ t)) := rfl
    rw [h4f]; simp only [H_odd]; ring
  -- Bound D2
  have hD2 : (D2.card : ℝ) ≤ (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (2 / (2 : ℝ) ^ k0) * ((3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2)))) := by
    split_ifs with h255
    · have hempty : D2 = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxSk := (Finset.mem_filter.mp hx).1
        have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2
        have hf := hx_facts x hxSk
        have hprod := (hgeom (g1 x) hf.2.2.2.2.1 (g2 x) hf.2.2.2.2.2.1 x hxSk rfl rfl).2
        have hle253 : 2 ^ t * 2 ^ (i + d - k0) ≤ 2 ^ 255 := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hp255 := p_gt_255
        have hm1 := Nat.mul_le_mul_left (2 ^ t) hprod.le
        have hm2 : 2 ^ t * (2 * 2 ^ (i + d - k0)) = 2 * (2 ^ t * 2 ^ (i + d - k0)) := by ring
        apply hnc1; dsimp only [c1Pred]; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    · have hfib := card_le_list_sum_fiber D2 pairList (fun x => (g1 x, g2 x))
        (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
      have hper : ∀ p12 ∈ pairList,
          ((D2.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
            ((2 : ℝ) ^ t * (4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0)) *
              ((if eSuf g p12.2 then 1 / ((runF (1, 1) p12.2).1 : ℝ) ^ 2 else 0) +
                (if eSuf g p12.2 then 1 / ((runF (1, 1) p12.2).2 : ℝ) ^ 2 else 0)) := by
        rintro ⟨γ1, γ2⟩ hp12
        set F := D2.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
        have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
        have hC'_R : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) := by exact_mod_cast hpos'.1
        have hD'_R : (0 : ℝ) < ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hpos'.2
        obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
        obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
        have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
        have hγ2_mem : γ2 ∈ pathsOf allKinds m := (Prod.mk.inj heqp).2 ▸ hγ2''
        obtain ⟨hγ1_len, hC1, hD1_lt⟩ := hEO_props γ1 hγ1_mem
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0D2 := (Finset.mem_filter.mp hx0).1
          have hx0Sk := (Finset.mem_filter.mp hx0D2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0D2).2
          have hp0 := (Finset.mem_filter.mp hx0).2
          have hmin := (hgeom γ1 hγ1_mem γ2 hγ2_mem x0 hx0Sk (Prod.mk.inj hp0).1 (Prod.mk.inj hp0).2).1
          have hsE : eSuf g γ2 := by
            rw [← (Prod.mk.inj hp0).2]
            exact eSuf_of_sufE x0 i g (2 * k0) (by omega) (Finset.mem_filter.mp hx0Sk).2.2.2
          rw [if_pos hsE, if_pos hsE]
          -- `F.card ≤ 1` because `2 * p < 2^k0 * D0 * C' * D' ≤ 2^k0 * C' * D`!
          have hM_gt : 2 * ECDSAAdd.p < 2 ^ t * (2 ^ k0 * (runF (2, 1) γ1).2 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2) := by
            dsimp only [c1Pred] at hnc1; rw [(Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2] at hnc1; omega
          -- Actually `F.card` is a Nat! If `F.card < 2`, then `F.card ≤ 1`!
          have hcF := forward_opt2_fiber_card F k0 m (by omega) γ1 γ2 hγ1_len (mem_pathsOf.mp hγ2_mem).1 hC1 hD1_lt
            (fun x hx => by
              have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
              have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
              have hi_eq : 2 * k0 + m = i := by omega
              exact ⟨hf.1, hf.2.1, by rw [hi_eq, hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], by rw [hi_eq]; exact hf.2.2.1, hf.2.2.2.2.2.2⟩)
          have hfrac_lt1 : (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) < (2 : ℝ) ^ t := by
            have hD0_R : (0 : ℝ) < ((runF (2, 1) γ1).2 : ℝ) := Nat.cast_pos.mpr (runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)).2
            rw [div_lt_iff₀ (by positivity)]
            have : (2 * (ECDSAAdd.p : ℝ)) < (2 : ℝ) ^ t * ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) := by
              exact_mod_cast hM_gt
            exact this
          have hF_lt2 : (F.card : ℝ) < (2 : ℝ) ^ t + 1 := by linarith
          have hF_nat : F.card ≤ 2 ^ t := by
            have : F.card < 2 ^ t + 1 := by exact_mod_cast hF_lt2
            omega
          have hc1 : (F.card : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast hF_nat
          have hsq : (min ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0 := by
            have h := pow_le_pow_left₀ (le_min hC'_R.le hD'_R.le) hmin 2
            refine h.trans_eq ?_
            rw [div_pow, mul_pow, ← pow_mul, mul_comm d 2, show ((2 : ℝ) ^ k0) ^ 2 = (4 : ℝ) ^ k0 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; norm_num
          have h1le : (1 : ℝ) ≤ (4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0) *
              (1 / ((runF (1, 1) γ2).1 : ℝ) ^ 2 + 1 / ((runF (1, 1) γ2).2 : ℝ) ^ 2) := by
            rcases le_total ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) with hle | hle
            · rw [min_eq_left hle] at hsq
              have h1 : (1 : ℝ) ≤ (4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0) / ((runF (1, 1) γ2).1 : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hsq
              have : (0 : ℝ) ≤ (4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0) * (1 / ((runF (1, 1) γ2).2 : ℝ) ^ 2) := by positivity
              linarith [show (4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0) / ((runF (1, 1) γ2).1 : ℝ) ^ 2 =
                  (4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0) * (1 / ((runF (1, 1) γ2).1 : ℝ) ^ 2) by ring]
            · rw [min_eq_right hle] at hsq
              have h1 : (1 : ℝ) ≤ (4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0) / ((runF (1, 1) γ2).2 : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hsq
              have : (0 : ℝ) ≤ (4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0) * (1 / ((runF (1, 1) γ2).1 : ℝ) ^ 2) := by positivity
              linarith [show (4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0) / ((runF (1, 1) γ2).2 : ℝ) ^ 2 =
                  (4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0) * (1 / ((runF (1, 1) γ2).2 : ℝ) ^ 2) by ring]
          calc (F.card : ℝ) ≤ (2 : ℝ) ^ t * 1 := by rw [mul_one]; exact hc1
            _ ≤ ((2 : ℝ) ^ t * (4 * (2 : ℝ) ^ (2 * d) / (4 : ℝ) ^ k0)) *
                  (1 / ((runF (1, 1) γ2).1 : ℝ) ^ 2 + 1 / ((runF (1, 1) γ2).2 : ℝ) ^ 2) := by
                have := mul_le_mul_of_nonneg_left h1le (show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity)
                linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; split_ifs <;> positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
      rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
      have hC := sum_paths_suffix_invCSq m g 1 1 (by omega) (by omega) (by omega)
      have hD := sum_paths_suffix_invDSq m g 1 1 (by omega) (by omega) (by omega)
      have hmR : ((m - g : Nat) : ℝ) ≤ ((i - g : Nat) : ℝ) := by exact_mod_cast (show m - g ≤ i - g by omega)
      have h4g : (0 : ℝ) < (4 : ℝ) ^ g := by positivity
      have hsum_le : ((pathsOf allKinds m).map (fun γ => (if eSuf g γ then 1 / ((runF (1, 1) γ).1 : ℝ) ^ 2 else 0) +
          (if eSuf g γ then 1 / ((runF (1, 1) γ).2 : ℝ) ^ 2 else 0))).sum ≤
          (3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2) := by
        rw [list_sum_add_real]; push_cast at hC hD
        have e1 : (1 / 4 : ℝ) ^ g * (1 / 1 ^ 2 + 1 / (2 * 1 ^ 2) + ((m - g : Nat) : ℝ) / (4 * 1 * 1)) =
            (3 / 2 + ((m - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g := by
          rw [one_div_pow]; field_simp; ring
        have e2 : (3 / 2 + ((m - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g ≤ (3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g :=
          div_le_div_of_nonneg_right (by linarith) h4g.le
        have e3 : 1 / (1 : ℝ) ^ 2 + ((m - g : Nat) : ℝ) / (2 * 1 * 1) ≤ 1 + ((i - g : Nat) : ℝ) / 2 := by
          norm_num; linarith
        linarith
      have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
          (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
            (fun p12 => (if eSuf g p12.2 then 1 / ((runF (1, 1) p12.2).1 : ℝ) ^ 2 else 0) +
              (if eSuf g p12.2 then 1 / ((runF (1, 1) p12.2).2 : ℝ) ^ 2 else 0))).sum ≤
          (3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2) := fun γ1 _ => by
        simp only [List.map_map, Function.comp_def]; exact hsum_le
      have h2 := list_sum_map_le _ _ _ hinner
      have hconst : ((pathsOf eo0Kinds (k0 - 1)).map (fun _ => (3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2))).sum =
          (2 : ℝ) ^ (k0 - 1) * ((3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2)) := by
        rw [List.map_const', List.sum_replicate, nsmul_eq_mul, pathsOf_length]
        have hl : eo0Kinds.length = 2 := rfl; rw [hl]; norm_cast
      rw [hconst] at h2
      refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
      have h4 : (4 : ℝ) ^ k0 = (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 := by rw [← mul_pow]; norm_num
      have h2k : (2 : ℝ) ^ k0 = 2 * (2 : ℝ) ^ (k0 - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [h4, h2k]; field_simp; ring
  exact hsplit.trans (add_le_add hD1 hD2)

theorem badDrop_k0_opt1_bound (i d t g k0 : Nat) (hk0 : 2 ≤ k0) (h2k : 2 * k0 + g ≤ i) (hd : d ≤ 255) :
    ((BadDrop_k0 i d g k0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d *
        ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => phiF3 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum *
        rhoF3 ^ (i - 2 * k0 - g) / (2 : ℝ) ^ g) +
      (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) *
        ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 =>
          (1 / 4 : ℝ) ^ g * (1 / ((runF (2, 1) γ1).1 : ℝ) ^ 2 + 1 / (2 * ((runF (2, 1) γ1).2 : ℝ) ^ 2) +
            ((i - 2 * k0 - g : Nat) : ℝ) / (4 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))) +
          (1 / ((runF (2, 1) γ1).2 : ℝ) ^ 2 +
            ((i - 2 * k0 - g : Nat) : ℝ) / (2 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))))).sum)) := by
  set Sk := BadDrop_k0 i d g k0
  set m : Nat := i - 2 * k0
  let pref : List StepKind := List.replicate k0 .E ++ [.O1]
  let g1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1)
  let g2 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m
  have hrunF_pref : runF (0, 1) pref = (2, 1) := by
    have hrep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
    rw [runF_append, hrep]; rfl
  have hx_facts : ∀ x ∈ Sk,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x ∧
      g1 x ∈ pathsOf eo0Kinds (k0 - 1) ∧
      g2 x ∈ pathsOf allKinds m := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hxD := hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hxD).1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x k0 hmem.2.1 hmem.2.2.1 hxp
    obtain ⟨hEO, _, _, _, _⟩ := forced_eo0_phase x k0 (by omega) hmem.2.1 hmem.2.2.1 hxp
    have hu_i := badDrop_alive i d hd hxD
    have htr_2k : traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0) = pref ++ g1 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) (k0 - 1)
      rw [show (k0 + 1) + (k0 - 1) = 2 * k0 by omega, htr1] at h1; exact h1
    have htr_i : traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m
      rw [show 2 * k0 + m = i by omega, htr_2k] at h1; exact h1
    exact ⟨hx0, hxp, hu_i, htr_i, mem_pathsOf.mpr ⟨traceKinds_length _ _, hEO⟩, mem_pathsOf_all (traceKinds_length _ _)⟩
  let pairList : List (List StepKind × List StepKind) :=
    (pathsOf eo0Kinds (k0 - 1)).flatMap (fun γ1 => (pathsOf allKinds m).map (fun γ2 => (γ1, γ2)))
  have hpair_mem : ∀ x ∈ Sk, (g1 x, g2 x) ∈ pairList := fun x hx => by
    have hf := hx_facts x hx
    exact List.mem_flatMap.mpr ⟨g1 x, hf.2.2.2.2.1, List.mem_map.mpr ⟨g2 x, hf.2.2.2.2.2, rfl⟩⟩
  have hF_eq : ∀ γ1 γ2 : List StepKind, runF (0, 1) (pref ++ γ1 ++ γ2) = runF (runF (2, 1) γ1) γ2 := by
    intro γ1 γ2; rw [runF_append, runF_append, hrunF_pref]
  let c1Pred : Nat → Prop := fun x =>
    let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) i
    2 ^ t * ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) ≤ ECDSAAdd.p
  set D1 := Sk.filter c1Pred
  set D2 := Sk.filter (fun x => ¬ c1Pred x)
  have hsplit : (Sk.card : ℝ) ≤ (D1.card : ℝ) + (D2.card : ℝ) := by
    have hsub : Sk ⊆ D1 ∪ D2 := fun x hx => by
      by_cases h : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hgeom : ∀ (γ1 γ2 : List StepKind), γ1 ∈ pathsOf eo0Kinds (k0 - 1) → γ2 ∈ pathsOf allKinds m →
      ∀ x0 ∈ Sk, g1 x0 = γ1 → g2 x0 = γ2 →
      min ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ≤ (2 : ℝ) ^ d ∧
      (runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 ≤ 2 ^ (i + d) := by
    intro γ1 γ2 hγ1 hγ2 x0 hx0 hg1 hg2
    have hf := hx_facts x0 hx0
    have hx0D := (Finset.mem_filter.mp hx0).1
    have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
    have hpos := runF_pos γ2 hpos1.1 hpos1.2
    have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i = pref ++ γ1 ++ γ2 := by rw [hf.2.2.2.1, hg1, hg2]
    have hval0 := SkywalkNat.iter_valid i (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i p_pos p_odd
      (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt hf.2.2.1))
    rw [htr0] at hB0
    have hdot0 := runF_runB_dot (pref ++ γ1 ++ γ2) 0 1
      (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v
    rw [hB0] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
    rw [hF_eq] at hdot0
    have hdotR : ((runF (runF (2, 1) γ1) γ2).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((runF (runF (2, 1) γ1) γ2).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
      exact_mod_cast hdot0.le.trans p_lt_256.le
    have hsumR : (2 : ℝ) ^ (256 - d) ≤ ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx0D).2
    have hmin : min ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ≤ (2 : ℝ) ^ d := by
      have h := min_le_of_dot (by exact_mod_cast hpos.1) (by exact_mod_cast hpos.2)
        (by exact_mod_cast hf.2.2.1) (by exact_mod_cast hval0.1) (by positivity) hsumR hdotR
      refine h.trans_eq ?_
      rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ d * (2 : ℝ) ^ (256 - d) by rw [← pow_add, show d + (256 - d) = 256 by omega]]
      field_simp
    have hmin_nat : min (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 ≤ 2 ^ d := by
      have : ((min (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 : Nat) : ℝ) ≤ (2 : ℝ) ^ d := by
        simpa only [Nat.cast_min] using hmin
      exact_mod_cast this
    have hmax_nat : max (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 ≤ 2 ^ i := by
      have h := runF_max_le (γ1 ++ γ2) 2 1
      rw [runF_append, List.length_append, (mem_pathsOf.mp hγ1).1, (mem_pathsOf.mp hγ2).1, show max 2 1 = 2 by decide,
        ← pow_succ] at h
      exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hprod : (runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 ≤ 2 ^ (i + d) := by
      have hm : (runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 =
          min (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 *
            max (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 := by
        rcases le_total (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 with h | h <;>
          simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, mul_comm]
      rw [hm, pow_add, mul_comm (2 ^ i) (2 ^ d)]
      exact Nat.mul_le_mul hmin_nat hmax_nat
    exact ⟨hmin, hprod⟩
  -- Bound D1
  have hD1 : (D1.card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d *
        ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => phiF3 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum *
        rhoF3 ^ (m - g) / (2 : ℝ) ^ g) := by
    have hfib := card_le_list_sum_fiber D1 pairList (fun x => (g1 x, g2 x))
      (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
    set fac : ℝ := 1 + 1 / (2 : ℝ) ^ t
    have hper : ∀ p12 ∈ pairList,
        ((D1.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
          (2 : ℝ) ^ 256 * (fac * (2 : ℝ) ^ d) *
            (if eSuf g p12.2 then phiF3 (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2 else 0) := by
      rintro ⟨γ1, γ2⟩ hp12
      obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
      obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
      have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
      have hγ2_mem : γ2 ∈ pathsOf allKinds m := (Prod.mk.inj heqp).2 ▸ hγ2''
      set F := D1.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      have hpos := runF_pos γ2 hpos1.1 hpos1.2
      have hC_R : (0 : ℝ) < ((runF (runF (2, 1) γ1) γ2).1 : ℝ) := by exact_mod_cast hpos.1
      have hD_R : (0 : ℝ) < ((runF (runF (2, 1) γ1) γ2).2 : ℝ) := by exact_mod_cast hpos.2
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0D1 := (Finset.mem_filter.mp hx0).1
        have hx0Sk := (Finset.mem_filter.mp hx0D1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0D1).2
        have hp0 := (Finset.mem_filter.mp hx0).2
        have hsE : eSuf g γ2 := by
          rw [← (Prod.mk.inj hp0).2]
          exact eSuf_of_sufE x0 i g (2 * k0) (by omega) (Finset.mem_filter.mp hx0Sk).2.2.2
        rw [if_pos hsE]
        obtain ⟨hmin, hprod⟩ := hgeom γ1 γ2 hγ1_mem hγ2_mem x0 hx0Sk (Prod.mk.inj hp0).1 (Prod.mk.inj hp0).2
        have htr0 := (hx_facts x0 hx0Sk).2.2.2.1
        rw [(Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2] at htr0
        have hCD_le : 2 ^ t * ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) ≤ ECDSAAdd.p := by
          dsimp only [c1Pred] at hc1_0; rwa [htr0, hF_eq] at hc1_0
        have hcop := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        rw [runF_append] at hcop
        have hcF := forward_prefix_fiber_card F
          (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; ⟨hf.1, hf.2.1⟩)
          i (pref ++ γ1 ++ γ2)
          (fun x hx => by
            have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
            exact ⟨by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1⟩)
          (by rw [hF_eq]; exact hpos.1) (by rw [hF_eq]; exact hpos.2) (by rw [hF_eq]; exact hcop)
        rw [hF_eq] at hcF
        have hdiv : ((ECDSAAdd.p / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) + 1 : Nat) : ℝ) ≤
            fac * (2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) := by
          have h1 : ((ECDSAAdd.p / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) : Nat) : ℝ) ≤
              (ECDSAAdd.p : ℝ) / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) := by
            simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p)
              (n := (runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2))
          have h3 : (ECDSAAdd.p : ℝ) / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) ≤
              (2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
          have hCDR : (2 : ℝ) ^ t * (((runF (runF (2, 1) γ1) γ2).1 : ℝ) * ((runF (runF (2, 1) γ1) γ2).2 : ℝ)) ≤
              (ECDSAAdd.p : ℝ) := by exact_mod_cast hCD_le
          have h2 : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ t) *
              ((ECDSAAdd.p : ℝ) / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ)) := by
            rw [div_mul_div_comm, one_mul, one_le_div (by positivity)]; exact hCDR
          have h5 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ t := by positivity
          have h6 := mul_le_mul_of_nonneg_left h3 h5
          dsimp only [fac]; push_cast
          have h4 : (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) =
              (2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) +
                1 / (2 : ℝ) ^ t * ((2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ)) := by ring
          rw [h4]; linarith
        have hinv := inv_prod_le_phiF3_of_min hC_R hD_R hmin
        have hcardR : (F.card : ℝ) ≤ fac * (2 : ℝ) ^ 256 /
            ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) := (Nat.cast_le.mpr hcF).trans hdiv
        have hfac_pos : 0 < fac := by dsimp [fac]; positivity
        calc (F.card : ℝ) ≤ fac * (2 : ℝ) ^ 256 *
              (1 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ)) := by
              linarith [show fac * (2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) =
                  fac * (2 : ℝ) ^ 256 * (1 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ)) by ring]
          _ ≤ fac * (2 : ℝ) ^ 256 * ((2 : ℝ) ^ d *
              phiF3 (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (2 : ℝ) ^ 256 * (fac * (2 : ℝ) ^ d) * phiF3 (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := phiF3_pos hC_R hD_R; have : 0 < fac := by dsimp [fac]; positivity
        split_ifs <;> positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
    have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
        (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
          (fun p12 => if eSuf g p12.2 then phiF3 (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2 else 0)).sum ≤
        phiF3 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * rhoF3 ^ (m - g) / (2 : ℝ) ^ g := fun γ1 _ => by
      simp only [List.map_map, Function.comp_def]
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      simpa only [Prod.mk.eta] using sum_pathsAll_F_suffix phiF3 rhoF3 (by unfold rhoF3; norm_num)
        (fun _ _ hC hD => phiF3_contract hC hD) (fun _ _ hC hD => phiF3_E_half hC hD) m g
        (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 (by omega) hpos1.1 hpos1.2
    have h2 := list_sum_map_le _ _ _ hinner
    have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => phiF3 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * rhoF3 ^ (m - g) / (2 : ℝ) ^ g)).sum =
        (rhoF3 ^ (m - g) / (2 : ℝ) ^ g) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => phiF3 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum := by
      rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
    rw [hpull] at h2
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
    ring
  -- Bound D2
  have hD2 : (D2.card : ℝ) ≤ (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) *
        ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 =>
          (1 / 4 : ℝ) ^ g * (1 / ((runF (2, 1) γ1).1 : ℝ) ^ 2 + 1 / (2 * ((runF (2, 1) γ1).2 : ℝ) ^ 2) +
            ((m - g : Nat) : ℝ) / (4 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))) +
          (1 / ((runF (2, 1) γ1).2 : ℝ) ^ 2 +
            ((m - g : Nat) : ℝ) / (2 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))))).sum)) := by
    split_ifs with h255
    · have hempty : D2 = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxSk := (Finset.mem_filter.mp hx).1
        have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2
        have hf := hx_facts x hxSk
        have hprod := (hgeom (g1 x) (g2 x) hf.2.2.2.2.1 hf.2.2.2.2.2 x hxSk rfl rfl).2
        have hle255 : 2 ^ t * 2 ^ (i + d) ≤ 2 ^ 255 := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hp255 := p_gt_255
        apply hnc1; dsimp only [c1Pred]; rw [hf.2.2.2.1, hF_eq]
        exact (Nat.mul_le_mul_left (2 ^ t) hprod).trans (hle255.trans hp255.le)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    · have hfib := card_le_list_sum_fiber D2 pairList (fun x => (g1 x, g2 x))
        (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
      have hper : ∀ p12 ∈ pairList,
          ((D2.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
            ((2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) *
              ((if eSuf g p12.2 then 1 / ((runF (runF (2, 1) p12.1) p12.2).1 : ℝ) ^ 2 else 0) +
                (if eSuf g p12.2 then 1 / ((runF (runF (2, 1) p12.1) p12.2).2 : ℝ) ^ 2 else 0)) := by
        rintro ⟨γ1, γ2⟩ hp12
        obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
        obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
        have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
        have hγ2_mem : γ2 ∈ pathsOf allKinds m := (Prod.mk.inj heqp).2 ▸ hγ2''
        set F := D2.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
        have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
        have hpos := runF_pos γ2 hpos1.1 hpos1.2
        have hC_R : (0 : ℝ) < ((runF (runF (2, 1) γ1) γ2).1 : ℝ) := by exact_mod_cast hpos.1
        have hD_R : (0 : ℝ) < ((runF (runF (2, 1) γ1) γ2).2 : ℝ) := by exact_mod_cast hpos.2
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0D2 := (Finset.mem_filter.mp hx0).1
          have hx0Sk := (Finset.mem_filter.mp hx0D2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0D2).2
          have hp0 := (Finset.mem_filter.mp hx0).2
          have hsE : eSuf g γ2 := by
            rw [← (Prod.mk.inj hp0).2]
            exact eSuf_of_sufE x0 i g (2 * k0) (by omega) (Finset.mem_filter.mp hx0Sk).2.2.2
          rw [if_pos hsE, if_pos hsE]
          have hmin := (hgeom γ1 γ2 hγ1_mem hγ2_mem x0 hx0Sk (Prod.mk.inj hp0).1 (Prod.mk.inj hp0).2).1
          have htr0 := (hx_facts x0 hx0Sk).2.2.2.1
          rw [(Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2] at htr0
          have hCD_gt : ECDSAAdd.p < 2 ^ t * ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) := by
            dsimp only [c1Pred] at hnc1; rw [htr0, hF_eq] at hnc1; omega
          have hcop := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
          rw [runF_append] at hcop
          have hcF := forward_prefix_fiber_card F
            (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; ⟨hf.1, hf.2.1⟩)
            i (pref ++ γ1 ++ γ2)
            (fun x hx => by
              have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
              have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
              exact ⟨by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1⟩)
            (by rw [hF_eq]; exact hpos.1) (by rw [hF_eq]; exact hpos.2) (by rw [hF_eq]; exact hcop)
          rw [hF_eq] at hcF
          have hq : ECDSAAdd.p / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) < 2 ^ t :=
            (Nat.div_lt_iff_lt_mul (Nat.mul_pos hpos.1 hpos.2)).mpr hCD_gt
          have hc1 : (F.card : ℝ) ≤ (2 : ℝ) ^ t := by
            have : F.card ≤ 2 ^ t := by omega
            exact_mod_cast this
          have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) * (1 / ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ^ 2 +
              1 / ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ^ 2) := by
            have hsq : (min ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ((runF (runF (2, 1) γ1) γ2).2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (2 * d) := by
              have h := pow_le_pow_left₀ (le_min hC_R.le hD_R.le) hmin 2
              exact h.trans_eq (by rw [← pow_mul, mul_comm])
            rcases le_total ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ((runF (runF (2, 1) γ1) γ2).2 : ℝ) with hle | hle
            · rw [min_eq_left hle] at hsq
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) / ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hsq
              have : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * d) * (1 / ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ^ 2) := by positivity
              linarith [show (2 : ℝ) ^ (2 * d) / ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ^ 2 =
                (2 : ℝ) ^ (2 * d) * (1 / ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ^ 2) by ring]
            · rw [min_eq_right hle] at hsq
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) / ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hsq
              have : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * d) * (1 / ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ^ 2) := by positivity
              linarith [show (2 : ℝ) ^ (2 * d) / ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ^ 2 =
                (2 : ℝ) ^ (2 * d) * (1 / ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ^ 2) by ring]
          calc (F.card : ℝ) ≤ (2 : ℝ) ^ t * 1 := by rw [mul_one]; exact hc1
            _ ≤ (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (1 / ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ^ 2 +
                1 / ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left h1le (by positivity)
            _ = ((2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) * (1 / ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ^ 2 +
                1 / ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ^ 2) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; split_ifs <;> positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
      rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
      have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
          (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
            (fun p12 => (if eSuf g p12.2 then 1 / ((runF (runF (2, 1) p12.1) p12.2).1 : ℝ) ^ 2 else 0) +
                (if eSuf g p12.2 then 1 / ((runF (runF (2, 1) p12.1) p12.2).2 : ℝ) ^ 2 else 0))).sum ≤
          (1 / 4 : ℝ) ^ g * (1 / ((runF (2, 1) γ1).1 : ℝ) ^ 2 + 1 / (2 * ((runF (2, 1) γ1).2 : ℝ) ^ 2) +
              ((m - g : Nat) : ℝ) / (4 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))) +
            (1 / ((runF (2, 1) γ1).2 : ℝ) ^ 2 +
              ((m - g : Nat) : ℝ) / (2 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))) := fun γ1 _ => by
        simp only [List.map_map, Function.comp_def]
        rw [list_sum_add_real]
        have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
        have hC := sum_paths_suffix_invCSq m g (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 (by omega) hpos1.1 hpos1.2
        have hD := sum_paths_suffix_invDSq m g (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 (by omega) hpos1.1 hpos1.2
        simp only [Prod.mk.eta] at hC hD
        exact add_le_add hC hD
      have h2 := list_sum_map_le _ _ _ hinner
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
  exact hsplit.trans (add_le_add hD1 hD2)


theorem sum_Icc2_split (f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, f k = (if 2 ≤ K then f 2 else 0) + (if 3 ≤ K then f 3 else 0) + ∑ k ∈ Finset.Icc 4 K, f k := by
  by_cases h3 : 3 ≤ K
  · have hs : Finset.Icc 2 K = insert 2 (insert 3 (Finset.Icc 4 K)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp), if_pos (by omega), if_pos h3]; ring
  · by_cases h2 : 2 ≤ K
    · have hK : K = 2 := by omega
      subst hK; simp
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), if_neg h2, if_neg h3]; simp

theorem sum_two_pow_Icc4_le (K : ℕ) : ∑ k ∈ Finset.Icc 4 K, (2 : ℝ) / (2 : ℝ) ^ k ≤ 1 / 4 := by
  by_cases hK : K < 4
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 4 ≤ K by omega)
    subst hn; clear hK
    have hrew : ∑ k ∈ Finset.Icc 4 (4 + n), (2 : ℝ) / (2 : ℝ) ^ k = (1 / 8 : ℝ) * ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j := by
      induction n with
      | zero => simp; norm_num
      | succ n ih =>
        rw [show 4 + (n + 1) = (4 + n) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
            Finset.sum_range_succ, mul_add, ← ih, pow_add, pow_add, one_div_pow]; ring
    rw [hrew]
    have hg := geom_sum_le_inv (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n + 1)
    linarith [show (1 / 8 : ℝ) * (1 / (1 - 1 / 2 : ℝ)) = 1 / 4 by norm_num]

theorem SA2_le : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => phiF3 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    1536573 / 1000000 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF3 P_F3 Q_F; norm_num

theorem SA3_le : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => phiF3 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    672653 / 1000000 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF3 P_F3 Q_F; norm_num

theorem SB2_le (y x : ℝ) (hy0 : 0 ≤ y) (hyx : y ≤ x) (g : ℕ) :
    ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 =>
      (1 / 4 : ℝ) ^ g * (1 / ((runF (2, 1) γ1).1 : ℝ) ^ 2 + 1 / (2 * ((runF (2, 1) γ1).2 : ℝ) ^ 2) +
        y / (4 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))) +
      (1 / ((runF (2, 1) γ1).2 : ℝ) ^ 2 + y / (2 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))))).sum ≤
    (1 / 4 : ℝ) ^ g * (1 / 8 + 5 / 9 + x / 12) + (10 / 9 + x / 6) := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  have h4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ g := by positivity
  norm_num [List.map, List.foldl]
  have := mul_le_mul_of_nonneg_left (show y / 12 ≤ x / 12 by linarith) h4
  nlinarith

theorem SB3_le (y x : ℝ) (hy0 : 0 ≤ y) (hyx : y ≤ x) (g : ℕ) :
    ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 =>
      (1 / 4 : ℝ) ^ g * (1 / ((runF (2, 1) γ1).1 : ℝ) ^ 2 + 1 / (2 * ((runF (2, 1) γ1).2 : ℝ) ^ 2) +
        y / (4 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))) +
      (1 / ((runF (2, 1) γ1).2 : ℝ) ^ 2 + y / (2 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))))).sum ≤
    (1 / 4 : ℝ) ^ g * (1 / 16 + 6458 / 11025 + x * (11 / 210)) + (12916 / 11025 + x * (11 / 105)) := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  have h4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ g := by positivity
  norm_num [List.map, List.foldl]
  have := mul_le_mul_of_nonneg_left (show y * (11 / 210) ≤ x * (11 / 210) by linarith) h4
  nlinarith


theorem badDrop_k0_two_bound (i d t g : Nat) (h : 4 + g ≤ i) (hd : d ≤ 255) :
    ((BadDrop_k0 i d g 2).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * (1536573 / 1000000 : ℝ) * rhoF3 ^ (i - 4 - g) / (2 : ℝ) ^ g) +
      (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) *
        ((1 / 4 : ℝ) ^ g * (1 / 8 + 5 / 9 + ((i - g : Nat) : ℝ) / 12) + (10 / 9 + ((i - g : Nat) : ℝ) / 6)))) := by
  have hb := badDrop_k0_opt1_bound i d t g 2 le_rfl (by omega) hd
  rw [show i - 2 * 2 - g = i - 4 - g by omega] at hb
  have hSA := SA2_le
  have hy : ((i - 4 - g : Nat) : ℝ) ≤ ((i - g : Nat) : ℝ) := by exact_mod_cast (show i - 4 - g ≤ i - g by omega)
  have hSB := SB2_le ((i - 4 - g : Nat) : ℝ) ((i - g : Nat) : ℝ) (Nat.cast_nonneg _) hy g
  refine hb.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hρ : 0 ≤ rhoF3 ^ (i - 4 - g) := by unfold rhoF3; positivity
    have hfac : 0 ≤ (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSA hfac) hρ) (by positivity)
  · split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSB (by positivity)) (by positivity)

theorem badDrop_k0_three_bound (i d t g : Nat) (h : 6 + g ≤ i) (hd : d ≤ 255) :
    ((BadDrop_k0 i d g 3).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * (672653 / 1000000 : ℝ) * rhoF3 ^ (i - 6 - g) / (2 : ℝ) ^ g) +
      (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) *
        ((1 / 4 : ℝ) ^ g * (1 / 16 + 6458 / 11025 + ((i - g : Nat) : ℝ) * (11 / 210)) +
          (12916 / 11025 + ((i - g : Nat) : ℝ) * (11 / 105))))) := by
  have hb := badDrop_k0_opt1_bound i d t g 3 (by norm_num) (by omega) hd
  rw [show i - 2 * 3 - g = i - 6 - g by omega] at hb
  have hSA := SA3_le
  have hy : ((i - 6 - g : Nat) : ℝ) ≤ ((i - g : Nat) : ℝ) := by exact_mod_cast (show i - 6 - g ≤ i - g by omega)
  have hSB := SB3_le ((i - 6 - g : Nat) : ℝ) ((i - g : Nat) : ℝ) (Nat.cast_nonneg _) hy g
  refine hb.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hρ : 0 ≤ rhoF3 ^ (i - 6 - g) := by unfold rhoF3; positivity
    have hfac : 0 ≤ (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSA hfac) hρ) (by positivity)
  · split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSB (by positivity)) (by positivity)


theorem badDrop_step_bound_w11 (i d t g : Nat) (hi2 : 2 ≤ i) (hd : d ≤ 255)
    (hg : 2 * min d (i / 2) + g ≤ i) (hg2 : g + 2 ≤ i) (pick : Nat → Bool) :
    ((BadDropE i d g).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * phiF3 2 1 * rhoF3 ^ (i - 1 - g) / (2 : ℝ) ^ g +
      (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * phiF3 2 1 * rhoF3 ^ (i - 2 - g) / (2 : ℝ) ^ g +
      (if 2 ≤ min d (i / 2) then (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * (1536573 / 1000000 : ℝ) * rhoF3 ^ (i - 4 - g) / (2 : ℝ) ^ g else 0) +
      (if 3 ≤ min d (i / 2) then (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * (672653 / 1000000 : ℝ) * rhoF3 ^ (i - 6 - g) / (2 : ℝ) ^ g else 0) +
      (∑ k0 ∈ Finset.Icc 4 (min d (i / 2)),
        if pick k0 then
          (4 * (1 + 1 / (2 : ℝ) ^ t)) * H_odd k0 * (2 : ℝ) ^ d / (4 : ℝ) ^ k0 * phiF3 1 1 * rhoF3 ^ (i - 2 * k0 - g) / (2 : ℝ) ^ g
        else 1 / (2 : ℝ) ^ k0) +
      (if d < i / 2 then 1 / (2 : ℝ) ^ (i - d) else 1 / (2 : ℝ) ^ (i / 2 + 1)) +
      (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ 256 * (((565153 : ℝ) + 79065 * ((i - g : Nat) : ℝ)) / (176400 * (4 : ℝ) ^ g) + ((799556 : ℝ) + 158130 * ((i - g : Nat) : ℝ)) / 176400)))) := by
  set kmax := min d (i / 2)
  set Ktail := if d < i / 2 then i - d else i / 2 + 1
  set Stail := (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ Ktail ∣ x)
  have hcov : BadDropE i d g ⊆ BadDrop_k0 i d g 0 ∪ BadDrop_k0 i d g 1 ∪
      (Finset.Icc 2 kmax).biUnion (fun k0 => BadDrop_k0 i d g k0) ∪ Stail := by
    intro x hxE
    have hx := (Finset.mem_filter.mp hxE).1
    have hsufx := (Finset.mem_filter.mp hxE).2
    have hmem := Finset.mem_filter.mp hx
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hmem.1
    by_cases ht : 2 ^ Ktail ∣ x
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem.1, ht⟩)
    · apply Finset.mem_union_left
      have hKpos : 1 ≤ Ktail := by dsimp [Ktail]; split_ifs <;> omega
      have hex : ∃ k, ¬ 2 ^ (k + 1) ∣ x := ⟨Ktail - 1, by rwa [Nat.sub_add_cancel hKpos]⟩
      let k0 := Nat.find hex
      have hk0_lt : k0 < Ktail := by
        have := Nat.find_min' hex (show ¬ 2 ^ ((Ktail - 1) + 1) ∣ x by rwa [Nat.sub_add_cancel hKpos]); omega
      have hdiv : 2 ^ k0 ∣ x := by
        cases hk : k0 with
        | zero => simp
        | succ j => have hnj := Nat.find_min hex (show j < k0 by omega); push_neg at hnj; exact hnj
      have hodd : (x / 2 ^ k0) % 2 = 1 := by
        have hndiv : ¬ 2 ^ (k0 + 1) ∣ x := Nat.find_spec hex
        by_contra he; apply hndiv; obtain ⟨q, hq⟩ := hdiv
        have hq_even : q % 2 = 0 := by
          have : x / 2 ^ k0 = q := by rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
          omega
        refine ⟨q / 2, ?_⟩; rw [hq, pow_succ, mul_assoc]; congr 1; omega
      have hmk : x ∈ BadDrop_k0 i d g k0 := Finset.mem_filter.mpr ⟨hx, hdiv, hodd, hsufx⟩
      by_cases h0 : k0 = 0
      · rw [h0] at hmk; exact Finset.mem_union_left _ (Finset.mem_union_left _ hmk)
      · by_cases h1 : k0 = 1
        · rw [h1] at hmk; exact Finset.mem_union_left _ (Finset.mem_union_right _ hmk)
        · -- Must have `k0 ≤ kmax`! (For `d < i / 2`, rule out `d < k0 < i - d`!)
          have hk0_le : k0 ≤ kmax := by
            dsimp only [kmax]
            by_cases hdi : d < i / 2
            · have hk_lt_id : k0 < i - d := by dsimp [Ktail] at hk0_lt; rw [if_pos hdi] at hk0_lt; exact hk0_lt
              suffices hle_d : k0 ≤ d by omega
              by_contra hgt_d
              by_cases h2k : 2 * k0 ≤ i
              · have hmono := skywalkNat_iter_sum_le x (2 * k0) i h2k
                have hsum_le : 2 ^ (256 - d) ≤ (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
                    (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v := hmem.2.trans hmono
                have hnat_lt := (forced_eo0_phase x k0 (by omega) hdiv hodd hxp).2.2.2.1
                have h256 := p_lt_256
                have hpow : 2 ^ (256 - d) * 2 ^ k0 ≥ 2 * 2 ^ 256 := by
                  rw [← pow_add, show 256 - d + k0 = (256 - d + k0 - 1) + 1 by omega, pow_succ']
                  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
                have hmul := Nat.mul_le_mul_right (2 ^ k0) hsum_le; omega
              · -- `i / 2 < k0 < i - d`, so `k0 + 1 ≤ i < 2 * k0`! Use `forced_eo0_step` at `j = i - (k0 + 1)`!
                set j := i - (k0 + 1)
                have hj : j ≤ k0 - 1 := by omega
                have hst := forced_eo0_step x k0 (by omega) hdiv hodd hxp j hj
                rw [← Function.iterate_add_apply, show j + (k0 + 1) = i by omega] at hst
                obtain ⟨_, hv_eq, _, _, hlin⟩ := hst
                set u_i := (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u
                set v_i := (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v
                have hv_bd : 2 ^ (d + 1) * v_i < ECDSAAdd.p := by
                  have hxv : 2 ^ k0 * (x / 2 ^ k0) = x := Nat.mul_div_cancel' hdiv
                  have hp1 : 2 ^ (d + 1) ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by omega)
                  have hm := Nat.mul_le_mul_right (x / 2 ^ k0) hp1
                  rw [hv_eq]; omega
                have hu_bd : 2 ^ (d + 1) * u_i < ECDSAAdd.p := by
                  have hp2 : 2 ^ (d + 1) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                  have hm := Nat.mul_le_mul_right u_i hp2
                  have hDpos : 0 < (runF (2, 1) (traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) j)).2 :=
                    (runF_pos _ (by omega : 0 < 2) (by omega : 0 < 1)).2
                  have hv0pos : 0 < x / 2 ^ k0 := by
                    by_contra h0'
                    have hz : x / 2 ^ k0 = 0 := by omega
                    rw [hz] at hodd; simp at hodd
                  have hterm : 1 ≤ (runF (2, 1) (traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) j)).2 * (x / 2 ^ k0) :=
                    Nat.mul_pos hDpos hv0pos
                  omega
                have hsum_lt : 2 ^ d * (u_i + v_i) < ECDSAAdd.p := by
                  have h2 : 2 * (2 ^ d * (u_i + v_i)) = 2 ^ (d + 1) * u_i + 2 ^ (d + 1) * v_i := by rw [pow_succ']; ring
                  omega
                have h256 := p_lt_256
                have hpow : 2 ^ d * 2 ^ (256 - d) = 2 ^ 256 := by rw [← pow_add, show d + (256 - d) = 256 by omega]
                have hge := Nat.mul_le_mul_left (2 ^ d) hmem.2
                omega
            · dsimp [Ktail] at hk0_lt; rw [if_neg hdi] at hk0_lt; omega
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k0, Finset.mem_Icc.mpr ⟨by omega, hk0_le⟩, hmk⟩)
  have hcard_split : ((BadDropE i d g).card : ℝ) ≤
      ((BadDrop_k0 i d g 0).card : ℝ) + ((BadDrop_k0 i d g 1).card : ℝ) +
      (∑ k0 ∈ Finset.Icc 2 kmax, ((BadDrop_k0 i d g k0).card : ℝ)) + (Stail.card : ℝ) := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (BadDrop_k0 i d g 0 ∪ BadDrop_k0 i d g 1) ((Finset.Icc 2 kmax).biUnion (fun k0 => BadDrop_k0 i d g k0))
    have h3 := Finset.card_union_le (BadDrop_k0 i d g 0) (BadDrop_k0 i d g 1)
    have h4 := Finset.card_biUnion_le (s := Finset.Icc 2 kmax) (t := fun k0 => BadDrop_k0 i d g k0)
    have hnat : (BadDropE i d g).card ≤ (BadDrop_k0 i d g 0).card + (BadDrop_k0 i d g 1).card +
        (∑ k0 ∈ Finset.Icc 2 kmax, (BadDrop_k0 i d g k0).card) + Stail.card := by omega
    exact_mod_cast hnat
  rw [sum_Icc2_split (fun k0 => ((BadDrop_k0 i d g k0).card : ℝ)) kmax] at hcard_split
  have hk2 : (if 2 ≤ kmax then ((BadDrop_k0 i d g 2).card : ℝ) else 0) ≤
      (2 : ℝ) ^ 256 * (if 2 ≤ kmax then (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * (1536573 / 1000000 : ℝ) * rhoF3 ^ (i - 4 - g) / (2 : ℝ) ^ g else 0) +
      (if 2 ≤ kmax then (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((1 / 4 : ℝ) ^ g * (1 / 8 + 5 / 9 + ((i - g : Nat) : ℝ) / 12) + (10 / 9 + ((i - g : Nat) : ℝ) / 6)))) else 0) := by
    by_cases hk : 2 ≤ kmax
    · rw [if_pos hk, if_pos hk, if_pos hk]; exact badDrop_k0_two_bound i d t g (by omega) hd
    · rw [if_neg hk, if_neg hk, if_neg hk]; simp
  have hk3 : (if 3 ≤ kmax then ((BadDrop_k0 i d g 3).card : ℝ) else 0) ≤
      (2 : ℝ) ^ 256 * (if 3 ≤ kmax then (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * (672653 / 1000000 : ℝ) * rhoF3 ^ (i - 6 - g) / (2 : ℝ) ^ g else 0) +
      (if 3 ≤ kmax then (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((1 / 4 : ℝ) ^ g * (1 / 16 + 6458 / 11025 + ((i - g : Nat) : ℝ) * (11 / 210)) + (12916 / 11025 + ((i - g : Nat) : ℝ) * (11 / 105))))) else 0) := by
    by_cases hk : 3 ≤ kmax
    · rw [if_pos hk, if_pos hk, if_pos hk]; exact badDrop_k0_three_bound i d t g (by omega) hd
    · rw [if_neg hk, if_neg hk, if_neg hk]; simp
  have h0 := badDrop_k0_zero_bound i d t g (by omega) hd (by omega)
  have h1 : ((BadDrop_k0 i d g 1).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * phiF3 2 1 * rhoF3 ^ (i - 2 - g) / (2 : ℝ) ^ g) +
      (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((3 / 4 + ((i - g : Nat) : ℝ) / 8) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 4)))) := by
    have hr : ((BadDrop_k0 i d g 1).card : ℝ) ≤ ((BadDrop_k0 (i - 1) d g 0).card : ℝ) := by exact_mod_cast badDrop_k0_one_reduce i d g (by omega) (by omega)
    have hb := badDrop_k0_zero_bound (i - 1) d t g (by omega) hd (by omega)
    rw [show i - 1 - 1 - g = i - 2 - g by omega] at hb
    refine (hr.trans hb).trans (add_le_add ?_ ?_)
    · exact le_rfl
    · split_ifs with h1 h2
      · rfl
      · positivity
      · omega
      · have hiR : ((i - 1 - g : Nat) : ℝ) ≤ ((i - g : Nat) : ℝ) := by exact_mod_cast (show i - 1 - g ≤ i - g by omega)
        have h4g : (0 : ℝ) < (4 : ℝ) ^ g := by positivity
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := div_le_div_of_nonneg_right (show (3 / 4 : ℝ) + ((i - 1 - g : Nat) : ℝ) / 8 ≤ 3 / 4 + ((i - g : Nat) : ℝ) / 8 by linarith) h4g.le
        linarith
  have hpos_k : ∀ k0 ∈ Finset.Icc 4 kmax,
      ((BadDrop_k0 i d g k0).card : ℝ) ≤
        (2 : ℝ) ^ 256 * (if pick k0 then
            (4 * (1 + 1 / (2 : ℝ) ^ t)) * H_odd k0 * (2 : ℝ) ^ d / (4 : ℝ) ^ k0 * phiF3 1 1 * rhoF3 ^ (i - 2 * k0 - g) / (2 : ℝ) ^ g
          else 1 / (2 : ℝ) ^ k0) +
        (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (2 / (2 : ℝ) ^ k0) * ((3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2)))) := by
    intro k0 hk0
    have h2le : 2 ≤ k0 := by have := (Finset.mem_Icc.mp hk0).1; omega
    have hle : k0 ≤ kmax := (Finset.mem_Icc.mp hk0).2
    cases hp : pick k0 with
    | true =>
      simpa only [↓reduceIte] using badDrop_k0_pos_bound i d k0 t g h2le (by omega) hd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : BadDrop_k0 i d g k0 ⊆ (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ k0 ∣ x) := fun x hx =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2.1⟩
      have hc : ((BadDrop_k0 i d g k0).card : ℝ) ≤ (2 : ℝ) ^ 256 * (1 / (2 : ℝ) ^ k0) :=
        ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (tail_k0_ge k0)).trans_eq (by ring)
      have hnn : 0 ≤ (if i + d + t ≤ 255 then (0 : ℝ) else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (2 / (2 : ℝ) ^ k0) * ((3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2)))) := by
        split_ifs <;> positivity
      linarith
  have hsum_pos := Finset.sum_le_sum hpos_k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pos
  have hd2_pos_sum : (∑ k0 ∈ Finset.Icc 4 kmax,
      if i + d + t ≤ 255 then (0 : ℝ) else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (2 / (2 : ℝ) ^ k0) * ((3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2)))) ≤
      (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (((3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2)) / 4))) := by
    split_ifs with h255
    · simp
    · have hfact : ∑ k0 ∈ Finset.Icc 4 kmax, (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (2 / (2 : ℝ) ^ k0) * ((3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2))) =
          ((2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2)))) * (∑ k0 ∈ Finset.Icc 4 kmax, 2 / (2 : ℝ) ^ k0) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
      rw [hfact]
      have := mul_le_mul_of_nonneg_left (sum_two_pow_Icc4_le kmax) (show (0 : ℝ) ≤ (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2))) by positivity)
      linarith
  have htail : (Stail.card : ℝ) ≤ (2 : ℝ) ^ 256 * (if d < i / 2 then 1 / (2 : ℝ) ^ (i - d) else 1 / (2 : ℝ) ^ (i / 2 + 1)) := by
    have ht := tail_k0_ge Ktail
    refine ht.trans_eq ?_
    dsimp only [Ktail]; split_ifs <;> ring
  have hSB2nn : (0 : ℝ) ≤ (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((1 / 4 : ℝ) ^ g * (1 / 8 + 5 / 9 + ((i - g : Nat) : ℝ) / 12) + (10 / 9 + ((i - g : Nat) : ℝ) / 6)))) := by split_ifs <;> positivity
  have hSB3nn : (0 : ℝ) ≤ (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((1 / 4 : ℝ) ^ g * (1 / 16 + 6458 / 11025 + ((i - g : Nat) : ℝ) * (11 / 210)) + (12916 / 11025 + ((i - g : Nat) : ℝ) * (11 / 105))))) := by split_ifs <;> positivity
  have hc2 : (if 2 ≤ kmax then (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((1 / 4 : ℝ) ^ g * (1 / 8 + 5 / 9 + ((i - g : Nat) : ℝ) / 12) + (10 / 9 + ((i - g : Nat) : ℝ) / 6)))) else 0) ≤
      (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((1 / 4 : ℝ) ^ g * (1 / 8 + 5 / 9 + ((i - g : Nat) : ℝ) / 12) + (10 / 9 + ((i - g : Nat) : ℝ) / 6)))) := by split_ifs <;> first | exact le_rfl | positivity
  have hc3 : (if 3 ≤ kmax then (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((1 / 4 : ℝ) ^ g * (1 / 16 + 6458 / 11025 + ((i - g : Nat) : ℝ) * (11 / 210)) + (12916 / 11025 + ((i - g : Nat) : ℝ) * (11 / 105))))) else 0) ≤
      (if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((1 / 4 : ℝ) ^ g * (1 / 16 + 6458 / 11025 + ((i - g : Nat) : ℝ) * (11 / 210)) + (12916 / 11025 + ((i - g : Nat) : ℝ) * (11 / 105))))) := by split_ifs <;> first | exact le_rfl | positivity
  have hd2_comb : (if i + d + t ≤ 255 then (0 : ℝ) else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((3 / 4 + ((i - g : Nat) : ℝ) / 8) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 4)))) +
      (if i + d + t ≤ 255 then (0 : ℝ) else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((3 / 4 + ((i - g : Nat) : ℝ) / 8) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 4)))) +
      (if i + d + t ≤ 255 then (0 : ℝ) else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((1 / 4 : ℝ) ^ g * (1 / 8 + 5 / 9 + ((i - g : Nat) : ℝ) / 12) + (10 / 9 + ((i - g : Nat) : ℝ) / 6)))) +
      (if i + d + t ≤ 255 then (0 : ℝ) else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * ((1 / 4 : ℝ) ^ g * (1 / 16 + 6458 / 11025 + ((i - g : Nat) : ℝ) * (11 / 210)) + (12916 / 11025 + ((i - g : Nat) : ℝ) * (11 / 105))))) +
      (if i + d + t ≤ 255 then (0 : ℝ) else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (((3 / 2 + ((i - g : Nat) : ℝ) / 4) / (4 : ℝ) ^ g + (1 + ((i - g : Nat) : ℝ) / 2)) / 4))) =
      (2 : ℝ) ^ 256 * (if i + d + t ≤ 255 then (0 : ℝ) else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ 256 * (((565153 : ℝ) + 79065 * ((i - g : Nat) : ℝ)) / (176400 * (4 : ℝ) ^ g) + ((799556 : ℝ) + 158130 * ((i - g : Nat) : ℝ)) / 176400))) := by
    split_ifs
    · ring
    · rw [one_div_pow]; field_simp; ring
  linarith

/-! ### 9. Sound 32-bit `DyadicHi` evaluator & `decide +kernel` bounds for all 5 Wave 11 envelopes -/

structure DyadicHi where
  m : Nat
  e : Int
  deriving Repr, DecidableEq

def DyadicHi.toReal (x : DyadicHi) : ℝ := (x.m : ℝ) * (2 : ℝ) ^ x.e

def DyadicHi.zero : DyadicHi := ⟨0, 0⟩
def DyadicHi.one : DyadicHi := ⟨1, 0⟩

def bitLen (n : Nat) : Nat :=
  let (n, a) := if n ≥ 18446744073709551616 then (n / 18446744073709551616, 64) else (n, 0)
  let (n, b) := if n ≥ 4294967296 then (n / 4294967296, a + 32) else (n, a)
  let (n, c) := if n ≥ 65536 then (n / 65536, b + 16) else (n, b)
  let (n, d) := if n ≥ 256 then (n / 256, c + 8) else (n, c)
  let (n, e) := if n ≥ 16 then (n / 16, d + 4) else (n, d)
  let (n, f) := if n ≥ 4 then (n / 4, e + 2) else (n, e)
  let (n, g) := if n ≥ 2 then (n / 2, f + 1) else (n, f)
  if n > 0 then g + 1 else g

def DyadicHi.norm (m : Nat) (e : Int) : DyadicHi :=
  if m = 0 then ⟨0, 0⟩
  else if m < 4294967296 then ⟨m, e⟩
  else
    let s := bitLen m - 32
    let p := 2 ^ s
    ⟨(m + p - 1) / p, e + (s : Int)⟩

def DyadicHi.ofNat (n : Nat) : DyadicHi := DyadicHi.norm n 0

def DyadicHi.shift (x : DyadicHi) (k : Int) : DyadicHi :=
  if x.m = 0 then ⟨0, 0⟩ else ⟨x.m, x.e + k⟩

def DyadicHi.mul (x y : DyadicHi) : DyadicHi := DyadicHi.norm (x.m * y.m) (x.e + y.e)

def DyadicHi.add (x y : DyadicHi) : DyadicHi :=
  if x.m = 0 then y
  else if y.m = 0 then x
  else if x.e ≥ y.e then
    let d := (x.e - y.e).toNat
    if d > 40 ∧ y.m ≤ 1099511627776 then DyadicHi.norm (x.m + 1) x.e
    else DyadicHi.norm (x.m * 2 ^ d + y.m) y.e
  else
    let d := (y.e - x.e).toNat
    if d > 40 ∧ x.m ≤ 1099511627776 then DyadicHi.norm (y.m + 1) y.e
    else DyadicHi.norm (y.m * 2 ^ d + x.m) x.e

def DyadicHi.ofRat (num den : Nat) : DyadicHi :=
  if num = 0 ∨ den = 0 then ⟨0, 0⟩
  else
    let bn := bitLen num
    let bd := bitLen den
    let s := if 32 + bd > bn then 32 + bd - bn else 0
    let m := (num * 2 ^ s + den - 1) / den
    DyadicHi.norm m (-(s : Int))

def DyadicHi.powAux : Nat → DyadicHi → DyadicHi → Nat → DyadicHi
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, n =>
    if n = 0 then acc
    else
      let acc' := if n % 2 = 1 then acc.mul base else acc
      DyadicHi.powAux fuel acc' (base.mul base) (n / 2)

def DyadicHi.pow (x : DyadicHi) (n : Nat) : DyadicHi := DyadicHi.powAux 12 DyadicHi.one x n

def DyadicHi.leRat (x : DyadicHi) (num den : Nat) : Bool :=
  if x.e ≥ 0 then x.m * 2 ^ x.e.toNat * den ≤ num
  else x.m * den ≤ num * 2 ^ (-x.e).toNat

def DyadicHi.leOracle (x y : DyadicHi) : Bool :=
  if x.m = 0 then true
  else if y.m = 0 then false
  else if x.e ≥ y.e then
    let d := (x.e - y.e).toNat
    if d > 40 then false else x.m * 2 ^ d ≤ y.m
  else
    let d := (y.e - x.e).toNat
    if d > 40 then true else x.m ≤ y.m * 2 ^ d

-- Soundness proofs for `DyadicHi` (each 3-8 lines!)
theorem DyadicHi.toReal_nonneg (x : DyadicHi) : 0 ≤ x.toReal := by
  unfold DyadicHi.toReal; positivity

theorem DyadicHi.toReal_zero : DyadicHi.zero.toReal = 0 := by simp [DyadicHi.zero, DyadicHi.toReal]
theorem DyadicHi.toReal_one : DyadicHi.one.toReal = 1 := by simp [DyadicHi.one, DyadicHi.toReal]

theorem DyadicHi.norm_sound (m : Nat) (e : Int) : (m : ℝ) * (2 : ℝ) ^ e ≤ (DyadicHi.norm m e).toReal := by
  unfold DyadicHi.norm DyadicHi.toReal
  by_cases h0 : m = 0
  · rw [if_pos h0]; subst h0; simp
  · rw [if_neg h0]
    by_cases hlt : m < 4294967296
    · rw [if_pos hlt]
    · rw [if_neg hlt]; dsimp only
      set s := bitLen m - 32
      have h1 : m ≤ ((m + 2 ^ s - 1) / 2 ^ s) * 2 ^ s := by
        have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
        have h := Nat.div_add_mod (m + 2 ^ s - 1) (2 ^ s)
        rw [Nat.mul_comm] at h
        have hmod := Nat.mod_lt (m + 2 ^ s - 1) hpos
        omega
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      have h1R : (m : ℝ) ≤ (((m + 2 ^ s - 1) / 2 ^ s : Nat) : ℝ) * (2 : ℝ) ^ s := by exact_mod_cast h1
      have hmul := mul_le_mul_of_nonneg_right h1R (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
      linarith

theorem DyadicHi.ofNat_sound (n : Nat) : (n : ℝ) ≤ (DyadicHi.ofNat n).toReal := by
  simpa using DyadicHi.norm_sound n 0

theorem DyadicHi.shift_sound (x : DyadicHi) (k : Int) : x.toReal * (2 : ℝ) ^ k ≤ (x.shift k).toReal := by
  unfold DyadicHi.shift DyadicHi.toReal
  split_ifs with h0
  · rw [h0]; simp
  · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf; exact le_rfl

theorem DyadicHi.mul_sound (x y : DyadicHi) : x.toReal * y.toReal ≤ (x.mul y).toReal := by
  unfold DyadicHi.mul
  have h := DyadicHi.norm_sound (x.m * y.m) (x.e + y.e)
  refine le_trans ?_ h
  unfold DyadicHi.toReal
  rw [Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf; exact le_rfl

theorem dyadic_add_aux (x y : DyadicHi) (hge : x.e ≥ y.e) :
    x.toReal + y.toReal ≤
      (if (x.e - y.e).toNat > 40 ∧ y.m ≤ 1099511627776 then DyadicHi.norm (x.m + 1) x.e
       else DyadicHi.norm (x.m * 2 ^ (x.e - y.e).toNat + y.m) y.e).toReal := by
  set d := (x.e - y.e).toNat
  have hd_eq : x.e = y.e + (d : Int) := by dsimp [d]; omega
  split_ifs with hbig
  · refine le_trans ?_ (DyadicHi.norm_sound (x.m + 1) x.e)
    unfold DyadicHi.toReal; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h1 : (y.m : ℝ) ≤ (2 : ℝ) ^ d := by
      have : y.m ≤ 2 ^ d := hbig.2.trans ((by decide : 1099511627776 ≤ 2 ^ 40).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      exact_mod_cast this
    rw [hd_eq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ y.e)
    linarith
  · refine le_trans ?_ (DyadicHi.norm_sound (x.m * 2 ^ d + y.m) y.e)
    unfold DyadicHi.toReal
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hd_eq,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    ring_nf; exact le_rfl

theorem DyadicHi.add_sound (x y : DyadicHi) : x.toReal + y.toReal ≤ (x.add y).toReal := by
  unfold DyadicHi.add
  split_ifs with hx0 hy0 hge
  · simp [DyadicHi.toReal, hx0]
  · simp [DyadicHi.toReal, hy0]
  · exact dyadic_add_aux x y hge
  · rw [add_comm]; exact dyadic_add_aux y x (by omega)

theorem DyadicHi.ofRat_sound (num den : Nat) (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (DyadicHi.ofRat num den).toReal := by
  unfold DyadicHi.ofRat
  by_cases hn0 : num = 0
  · subst hn0; simp [DyadicHi.toReal]
  · have hcond : ¬ (num = 0 ∨ den = 0) := by omega
    rw [if_neg hcond]; dsimp only
    set s := if 32 + bitLen den > bitLen num then 32 + bitLen den - bitLen num else 0
    refine le_trans ?_ (DyadicHi.norm_sound ((num * 2 ^ s + den - 1) / den) (-(s : Int)))
    have h1 : num * 2 ^ s ≤ ((num * 2 ^ s + den - 1) / den) * den := by
      have h := Nat.div_add_mod (num * 2 ^ s + den - 1) den
      rw [Nat.mul_comm] at h
      have hmod := Nat.mod_lt (num * 2 ^ s + den - 1) hden
      omega
    have h1R : (num : ℝ) * (2 : ℝ) ^ s ≤ (((num * 2 ^ s + den - 1) / den : Nat) : ℝ) * (den : ℝ) := by exact_mod_cast h1
    rw [zpow_neg, zpow_natCast]
    rw [div_le_iff₀ (by exact_mod_cast hden : (0 : ℝ) < den)]
    have h2 := mul_le_mul_of_nonneg_right h1R (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ s)⁻¹)
    have h2ne : (2 : ℝ) ^ s ≠ 0 := by positivity
    calc (num : ℝ) = ((num : ℝ) * (2 : ℝ) ^ s) * ((2 : ℝ) ^ s)⁻¹ := by field_simp [h2ne]
      _ ≤ ((((num * 2 ^ s + den - 1) / den : Nat) : ℝ) * (den : ℝ)) * ((2 : ℝ) ^ s)⁻¹ := h2
      _ = (((num * 2 ^ s + den - 1) / den : Nat) : ℝ) * ((2 : ℝ) ^ s)⁻¹ * (den : ℝ) := by ring

theorem DyadicHi.powAux_sound : ∀ (fuel : Nat) (acc base : DyadicHi) (n : Nat),
    n < 2 ^ fuel → acc.toReal * base.toReal ^ n ≤ (DyadicHi.powAux fuel acc base n).toReal
  | 0, acc, base, n, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [DyadicHi.powAux]
  | fuel + 1, acc, base, n, hn => by
    dsimp only [DyadicHi.powAux]
    by_cases h0 : n = 0
    · rw [if_pos h0]; subst h0; simp
    · rw [if_neg h0]
      have hn2 : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
      have hih := DyadicHi.powAux_sound fuel (if n % 2 = 1 then acc.mul base else acc) (base.mul base) (n / 2) hn2
      refine le_trans ?_ hih
      have hb2 : (base.toReal ^ 2) ^ (n / 2) ≤ (base.mul base).toReal ^ (n / 2) := by
        apply pow_le_pow_left₀ (by positivity)
        simpa only [sq] using DyadicHi.mul_sound base base
      split_ifs with hmod
      · have hne : n = 2 * (n / 2) + 1 := by omega
        have h1 : acc.toReal * base.toReal ^ n = (acc.toReal * base.toReal) * (base.toReal ^ 2) ^ (n / 2) := by
          conv_lhs => rw [hne]
          rw [pow_succ, pow_mul]; ring
        rw [h1]
        exact mul_le_mul (DyadicHi.mul_sound acc base) hb2 (by positivity) (DyadicHi.toReal_nonneg _)
      · have hne : n = 2 * (n / 2) := by omega
        have h1 : acc.toReal * base.toReal ^ n = acc.toReal * (base.toReal ^ 2) ^ (n / 2) := by
          conv_lhs => rw [hne]
          rw [pow_mul]
        rw [h1]
        exact mul_le_mul_of_nonneg_left hb2 (DyadicHi.toReal_nonneg _)

theorem DyadicHi.pow_sound (x : DyadicHi) (n : Nat) (hn : n < 4096) :
    x.toReal ^ n ≤ (x.pow n).toReal := by
  simpa only [DyadicHi.toReal_one, one_mul] using DyadicHi.powAux_sound 12 DyadicHi.one x n (by omega)

theorem DyadicHi.leRat_sound (x : DyadicHi) (num den : Nat) (hden : 0 < den)
    (h : x.leRat num den = true) : x.toReal ≤ (num : ℝ) / (den : ℝ) := by
  unfold DyadicHi.leRat at h
  unfold DyadicHi.toReal
  rw [le_div_iff₀ (by exact_mod_cast hden : (0 : ℝ) < den)]
  split_ifs at h with hge
  · have hnat : x.m * 2 ^ x.e.toNat * den ≤ num := by simpa only [decide_eq_true_eq] using h
    have hR : (x.m : ℝ) * (2 : ℝ) ^ x.e.toNat * (den : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnat
    have he : (x.e.toNat : Int) = x.e := Int.toNat_of_nonneg hge
    rwa [← zpow_natCast, he] at hR
  · have hnat : x.m * den ≤ num * 2 ^ (-x.e).toNat := by simpa only [decide_eq_true_eq] using h
    have hR : (x.m : ℝ) * (den : ℝ) ≤ (num : ℝ) * (2 : ℝ) ^ (-x.e).toNat := by exact_mod_cast hnat
    have he : ((-x.e).toNat : Int) = -x.e := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, he, zpow_neg] at hR
    have h2 : (2 : ℝ) ^ x.e ≠ 0 := by positivity
    have hm := mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ x.e)
    calc (x.m : ℝ) * (2 : ℝ) ^ x.e * (den : ℝ) = ((x.m : ℝ) * (den : ℝ)) * (2 : ℝ) ^ x.e := by ring
      _ ≤ ((num : ℝ) * ((2 : ℝ) ^ x.e)⁻¹) * (2 : ℝ) ^ x.e := hm
      _ = (num : ℝ) := by field_simp [h2]

-- Precomputed computable `DyadicHi` constants matching all 8 potentials!
def d_rhoF3 : DyadicHi := ⟨2716137318, -32⟩
def d_f11_3 : DyadicHi := ⟨3772286973, -29⟩
def d_f21_3 : DyadicHi := ⟨2905930447, -30⟩

def d_rhoF (a : Nat) : DyadicHi :=
  if a = 4 then DyadicHi.ofRat 4178 10000
  else if a = 5 then DyadicHi.ofRat 14331 50000
  else if a = 7 then DyadicHi.ofRat 13763 100000
  else DyadicHi.ofRat 6743 100000

def d_rhoEO (a : Nat) : DyadicHi :=
  if a = 4 then DyadicHi.ofRat 4178 10000
  else if a = 5 then DyadicHi.ofRat 25523 100000
  else if a = 7 then DyadicHi.ofRat 6487 50000
  else DyadicHi.ofRat 409 6250

def d_f11 (a : Nat) : DyadicHi :=
  if a = 4 then DyadicHi.ofRat 83711161 10000000
  else if a = 5 then DyadicHi.ofRat 21568541 3840000
  else if a = 7 then DyadicHi.ofRat 23104807 3840000
  else DyadicHi.ofRat 4320337 640000

def d_f21 (a : Nat) : DyadicHi :=
  if a = 4 then DyadicHi.ofRat 382969 156250
  else if a = 5 then DyadicHi.ofRat 305695253 243000000
  else if a = 7 then DyadicHi.ofRat 356527757 486000000
  else DyadicHi.ofRat 416512637 972000000

/-- Upper bound for `Σ_{γ1 ∈ eo0 paths of length k0 - 1} φ(runF (2,1) γ1)`: exact sums for `a = 4, k0 ≤ 4`. -/
def d_SA (a k0 : Nat) : DyadicHi :=
  if a = 4 ∧ k0 = 2 then DyadicHi.ofRat 503093 625000
  else if a = 4 ∧ k0 = 3 then DyadicHi.ofRat 2552543 10000000
  else if a = 4 ∧ k0 = 4 then DyadicHi.ofRat 160073 2000000
  else if a = 5 ∧ k0 = 2 then DyadicHi.ofRat 151363309 500000000
  else if a = 5 ∧ k0 = 3 then DyadicHi.ofRat 17777243 250000000
  else if a = 5 ∧ k0 = 4 then DyadicHi.ofRat 16618701 1000000000
  else if a = 7 ∧ k0 = 2 then DyadicHi.ofRat 91145729 1000000000
  else if a = 7 ∧ k0 = 3 then DyadicHi.ofRat 11070559 1000000000
  else if a = 7 ∧ k0 = 4 then DyadicHi.ofRat 668249 500000000
  else if a = 9 ∧ k0 = 2 then DyadicHi.ofRat 5421183 200000000
  else if a = 9 ∧ k0 = 3 then DyadicHi.ofRat 334919 200000000
  else if a = 9 ∧ k0 = 4 then DyadicHi.ofRat 10259 100000000
  else (d_f21 a).mul ((d_rhoEO a).pow (k0 - 1))

def d_rhoB (a2 : Nat) : DyadicHi :=
  if a2 = 4 then DyadicHi.ofRat 19755 100000
  else if a2 = 5 then DyadicHi.ofRat 13797 100000
  else DyadicHi.ofRat 1351 20000

def d_S2fac (a2 : Nat) : DyadicHi :=
  if a2 = 4 then DyadicHi.ofRat 200000 4187997
  else if a2 = 5 then DyadicHi.ofRat 48 2975
  else DyadicHi.ofRat 76800 30471091

def d_S3o1 (a2 : Nat) : DyadicHi :=
  if a2 = 4 then DyadicHi.ofRat 1945543603 250000000
  else if a2 = 5 then DyadicHi.ofRat 1699786401 273238528
  else DyadicHi.ofRat 38612275 7554304

def d_S3o2 (a2 : Nat) : DyadicHi :=
  if a2 = 4 then DyadicHi.ofRat 4669304647 500000000
  else if a2 = 5 then DyadicHi.ofRat 5099359203 683096320
  else DyadicHi.ofRat 23167365 3777152

def d_opt1C (a2 : Nat) : DyadicHi :=
  if a2 = 4 then DyadicHi.ofRat 4209 128
  else if a2 = 5 then DyadicHi.ofRat 15119 256
  else DyadicHi.ofRat 819689 4096

def d_sqrt2Hi : DyadicHi := DyadicHi.ofRat 14143 10000

def d_powHalfHi (n : Nat) : DyadicHi :=
  if n % 2 = 0 then DyadicHi.one.shift ((n / 2 : Nat) : Int)
  else d_sqrt2Hi.shift ((n / 2 : Nat) : Int)

def d_sumRange (f : Nat → DyadicHi) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 => (d_sumRange f n).add (f n)

theorem d_sumRange_sound (f : Nat → DyadicHi) (g : Nat → ℝ) (h : ∀ j, g j ≤ (f j).toReal) (N : Nat) :
    ∑ j ∈ Finset.range N, g j ≤ (d_sumRange f N).toReal := by
  induction N with
  | zero => simp [d_sumRange, DyadicHi.toReal_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, d_sumRange]
    exact (add_le_add ih (h n)).trans (DyadicHi.add_sound _ _)

def d_H_odd_small (k0 : Nat) : DyadicHi :=
  d_sumRange (fun j => DyadicHi.ofRat 1 (2 * j + 1)) (2 ^ (k0 - 1))

def d_H_odd_val : Nat → DyadicHi
  | 0 => ⟨2147483648, -31⟩
  | 1 => ⟨2147483648, -31⟩
  | 2 => ⟨2863311531, -31⟩
  | 3 => ⟨3599591640, -31⟩
  | 4 => ⟨2170891675, -30⟩
  | 5 => ⟨2542760983, -30⟩
  | 6 => ⟨2914826069, -30⟩
  | 7 => ⟨3286940265, -30⟩
  | _ => ⟨3659066761, -30⟩

theorem d_H_odd_val_eq (k0 : Nat) (hk : k0 ≤ 8) : d_H_odd_val k0 = d_H_odd_small k0 := by
  interval_cases k0 <;> decide +kernel

def d_H_odd (k0 : Nat) : DyadicHi :=
  if k0 ≤ 8 then d_H_odd_val k0
  else (d_H_odd_val 8).add (DyadicHi.ofRat (21661 * (k0 - 8)) 62500)

def d_opt1Sum (k0 a2 : Nat) : DyadicHi :=
  if k0 ≤ 8 then
    d_sumRange (fun j => (DyadicHi.ofRat (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0)).pow a2) (2 ^ (k0 - 1))
  else (d_opt1C a2).shift (((k0 - 3 : Nat) : Int))

def d_opt2Sum2 (k0 a2 : Nat) : DyadicHi :=
  (DyadicHi.ofRat (2 ^ a2 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) * 2 - (2 ^ a2 - 2) * 2 ^ 30 * 62500)
    (2 ^ 30 * 62500 * 2)).shift (k0 : Int)


def d_opt2Sum (k0 a2 : Nat) : DyadicHi :=
  if k0 ≤ 8 then
    d_sumRange (fun j =>
      (DyadicHi.ofRat (2 ^ k0 + (2 * j + 1)) (2 * j + 1)).mul
        ((DyadicHi.ofRat (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0)).pow a2)) (2 ^ (k0 - 1))
  else d_opt2Sum2 k0 a2


theorem phiF4_le_of_sqrt {C D s : ℝ} (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hss : s ^ 2 ≤ C * D) :
    phiF4 C D ≤ P_F4 C D / (10000000 * C ^ 2 * D ^ 2 * s * (C + D) ^ 45 * Q_F C D) := by
  have hsq : s ≤ Real.sqrt (C * D) := by
    rw [show s = Real.sqrt (s ^ 2) from (Real.sqrt_sq hs.le).symm]; exact Real.sqrt_le_sqrt hss
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hP : 0 ≤ P_F4 C D := by unfold P_F4; positivity
  unfold phiF4
  apply div_le_div_of_nonneg_left hP (by positivity)
  gcongr


theorem SAF4_2 : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => phiF4 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    503093 / 625000 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  norm_num
  have h0 := phiF4_le_of_sqrt (C := 4) (D := 1) (s := 20000000000 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := phiF4_le_of_sqrt (C := 4) (D := 3) (s := 34641016151 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P_F4 Q_F at h0 h1; norm_num at h0 h1; linarith


theorem SAF4_3 : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => phiF4 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    2552543 / 10000000 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  norm_num
  have h0 := phiF4_le_of_sqrt (C := 8) (D := 1) (s := 28284271247 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := phiF4_le_of_sqrt (C := 8) (D := 3) (s := 48989794855 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := phiF4_le_of_sqrt (C := 8) (D := 5) (s := 63245553203 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := phiF4_le_of_sqrt (C := 8) (D := 7) (s := 74833147735 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P_F4 Q_F at h0 h1 h2 h3; norm_num at h0 h1 h2 h3; linarith


theorem SAF4_4 : ((pathsOf eo0Kinds (4 - 1)).map (fun γ1 => phiF4 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    160073 / 2000000 := by
  simp only [show 4 - 1 = 3 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  norm_num
  have h0 := phiF4_le_of_sqrt (C := 16) (D := 1) (s := 40000000000 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := phiF4_le_of_sqrt (C := 16) (D := 3) (s := 69282032302 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := phiF4_le_of_sqrt (C := 16) (D := 5) (s := 89442719099 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := phiF4_le_of_sqrt (C := 16) (D := 7) (s := 105830052442 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := phiF4_le_of_sqrt (C := 16) (D := 9) (s := 120000000000 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := phiF4_le_of_sqrt (C := 16) (D := 11) (s := 132664991614 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := phiF4_le_of_sqrt (C := 16) (D := 13) (s := 144222051018 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := phiF4_le_of_sqrt (C := 16) (D := 15) (s := 154919333848 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P_F4 Q_F at h0 h1 h2 h3 h4 h5 h6 h7; norm_num at h0 h1 h2 h3 h4 h5 h6 h7; linarith

theorem SAF5_2 : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => phiF5 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    151363309 / 500000000 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF5 P_F5 Q_F; norm_num

theorem SAF5_3 : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => phiF5 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    17777243 / 250000000 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF5 P_F5 Q_F; norm_num

theorem SAF5_4 : ((pathsOf eo0Kinds (4 - 1)).map (fun γ1 => phiF5 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    16618701 / 1000000000 := by
  simp only [show 4 - 1 = 3 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF5 P_F5 Q_F; norm_num

theorem SAF7_2 : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => phiF7 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    91145729 / 1000000000 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF7 P_F7 Q_F; norm_num

theorem SAF7_3 : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => phiF7 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    11070559 / 1000000000 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF7 P_F7 Q_F; norm_num

theorem SAF7_4 : ((pathsOf eo0Kinds (4 - 1)).map (fun γ1 => phiF7 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    668249 / 500000000 := by
  simp only [show 4 - 1 = 3 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF7 P_F7 Q_F; norm_num

theorem SAF9_2 : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => phiF9 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    5421183 / 200000000 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF9 P_F9 Q_F; norm_num

theorem SAF9_3 : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => phiF9 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    334919 / 200000000 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF9 P_F9 Q_F; norm_num

theorem SAF9_4 : ((pathsOf eo0Kinds (4 - 1)).map (fun γ1 => phiF9 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    10259 / 100000000 := by
  simp only [show 4 - 1 = 3 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF9 P_F9 Q_F; norm_num

def fwdOfNat (a : Nat) : FwdSpec :=
  if a = 4 then fwdSpec4 else if a = 5 then fwdSpec5 else if a = 7 then fwdSpec7 else fwdSpec9

def backOfNat (a2 : Nat) : BackSpec :=
  if a2 = 4 then backSpec4 else if a2 = 5 then backSpec5 else backSpec7

def isValidFwd (a : Nat) : Bool := a == 4 || a == 5 || a == 7 || a == 9
def isValidBack (a2 : Nat) : Bool := a2 == 4 || a2 == 5 || a2 == 7

-- Soundness of the `DyadicHi` helper evaluators
theorem d_H_odd_small_sound (k0 : Nat) : H_odd k0 ≤ (d_H_odd_small k0).toReal :=
  d_sumRange_sound _ _ (fun j => by simpa only [Nat.cast_one] using DyadicHi.ofRat_sound 1 (2 * j + 1) (by omega)) _

theorem DdH8_bound : DdH 8 + 1 / (6 * 4 ^ 8) ≤ (21661 : ℝ) / 62500 := by
  have h1 : DdH 8 ≤ (d_sumRange (fun j => DyadicHi.ofRat 1 (2 * (2 ^ (8 - 1) + j) + 1)) (2 ^ (8 - 1))).toReal := by
    unfold DdH
    exact d_sumRange_sound _ _ (fun j => by
      simpa only [Nat.cast_one] using DyadicHi.ofRat_sound 1 (2 * (2 ^ (8 - 1) + j) + 1) (by omega)) _
  have h2 := DyadicHi.leRat_sound (d_sumRange (fun j => DyadicHi.ofRat 1 (2 * (2 ^ (8 - 1) + j) + 1)) (2 ^ (8 - 1)))
    2129347319 6144000000 (by norm_num) (by decide +kernel)
  push_cast at h1 h2
  calc DdH 8 + 1 / (6 * 4 ^ 8) ≤ (2129347319 : ℝ) / 6144000000 + 1 / (6 * 4 ^ 8) := by linarith
    _ = (21661 : ℝ) / 62500 := by norm_num

theorem H_odd8_le : H_odd 8 ≤ (3659066761 : ℝ) / 2 ^ 30 := by
  have h := d_H_odd_small_sound 8
  rw [← d_H_odd_val_eq 8 (by decide)] at h
  refine h.trans (le_of_eq ?_)
  simp only [d_H_odd_val, DyadicHi.toReal]; norm_num

theorem H_odd_le_lin (k0 : Nat) (hk : 8 < k0) :
    H_odd k0 ≤ (3659066761 : ℝ) / 2 ^ 30 + ((k0 - 8 : Nat) : ℝ) * (21661 / 62500) :=
  (H_odd_ge8_c _ DdH8_bound k0 (by omega)).trans (by linarith [H_odd8_le])

theorem d_opt2Sum2_sound (k0 a2 : Nat) (hk : 8 < k0) (ha : 4 ≤ a2) :
    opt2Sum k0 a2 ≤ (d_opt2Sum2 k0 a2).toReal := by
  refine (opt2Sum_chord k0 a2 (by omega) ha).trans ?_
  have hH := H_odd_le_lin k0 hk
  have h2a : 2 ≤ 2 ^ a2 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2 ^ a2 - 2) * 2 ^ 30 * 62500 ≤ 2 ^ a2 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) * 2 := by
    have : (2 ^ a2 - 2) * 2 ^ 30 * 62500 ≤ 2 ^ a2 * (2 ^ 30 * 62500) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    refine this.trans ?_
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have : 2 ^ 30 * 62500 ≤ 3659066761 * 62500 := by norm_num
    omega
  have hval := DyadicHi.ofRat_sound (2 ^ a2 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) * 2 - (2 ^ a2 - 2) * 2 ^ 30 * 62500)
    (2 ^ 30 * 62500 * 2) (by norm_num)
  have hsh := DyadicHi.shift_sound (DyadicHi.ofRat (2 ^ a2 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) * 2 - (2 ^ a2 - 2) * 2 ^ 30 * 62500)
    (2 ^ 30 * 62500 * 2)) (k0 : Int)
  unfold d_opt2Sum2
  refine le_trans ?_ hsh
  rw [Nat.cast_sub hsub] at hval
  simp only [Nat.cast_mul, Nat.cast_sub h2a, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hval
  rw [zpow_natCast]
  have hK : (0 : ℝ) < 2 ^ k0 := by positivity
  have hA : (0 : ℝ) < 2 ^ a2 := by positivity
  have hk1 : (2 : ℝ) ^ k0 = 2 * 2 ^ (k0 - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  set H := H_odd k0
  set A : ℝ := 2 ^ a2
  set q : ℝ := ((k0 - 8 : Nat) : ℝ)
  have key : A * 2 ^ k0 * H + 2 ^ (k0 - 1) * (2 - A) ≤
      2 ^ k0 * ((A * (3659066761 * 62500 + 21661 * q * 2 ^ 30) * 2 - (A - 2) * 2 ^ 30 * 62500) /
        (2 ^ 30 * 62500 * 2)) := by
    rw [hk1]
    have hHq : H ≤ 3659066761 / 2 ^ 30 + q * (21661 / 62500) := hH
    have : A * H ≤ A * (3659066761 / 2 ^ 30 + q * (21661 / 62500)) := mul_le_mul_of_nonneg_left hHq hA.le
    have hk1p : (0 : ℝ) < 2 ^ (k0 - 1) := by positivity
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * 2 ^ (k0 - 1))
    field_simp
    nlinarith [this]
  refine key.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hval hK.le


theorem d_H_odd_sound (k0 : Nat) : H_odd k0 ≤ (d_H_odd k0).toReal := by
  unfold d_H_odd; split_ifs with h8
  · rw [d_H_odd_val_eq k0 h8]; exact d_H_odd_small_sound k0
  · rw [d_H_odd_val_eq 8 (by decide)]
    refine (H_odd_ge8_c _ DdH8_bound k0 (by omega)).trans ((add_le_add (d_H_odd_small_sound 8) ?_).trans (DyadicHi.add_sound _ _))
    have h := DyadicHi.ofRat_sound (21661 * (k0 - 8)) 62500 (by decide)
    push_cast at h
    linarith

theorem d_powHalfHi_sound (n : Nat) : powHalfHi n ≤ (d_powHalfHi n).toReal := by
  unfold powHalfHi d_powHalfHi
  split_ifs with h
  · have h1 := DyadicHi.shift_sound DyadicHi.one ((n / 2 : Nat) : Int)
    simpa only [DyadicHi.toReal_one, one_mul, zpow_natCast] using h1
  · have h1 : (14143 / 10000 : ℝ) ≤ d_sqrt2Hi.toReal := by
      simpa only [Nat.cast_ofNat] using DyadicHi.ofRat_sound 14143 10000 (by decide)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n / 2))
    exact h2.trans (by simpa only [zpow_natCast] using DyadicHi.shift_sound d_sqrt2Hi ((n / 2 : Nat) : Int))

theorem d_opt1Sum_sound (k0 a2 : Nat) (ha2 : isValidBack a2 = true) : opt1Sum k0 a2 ≤ (d_opt1Sum k0 a2).toReal := by
  unfold d_opt1Sum; split_ifs with h8
  · unfold opt1Sum
    have ha2_lt' : a2 < 4096 := by
      simp only [isValidBack, Bool.or_eq_true, beq_iff_eq] at ha2; omega
    have hper : ∀ j < 2 ^ (k0 - 1),
        (2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) ^ a2 ≤
        ((DyadicHi.ofRat (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0)).pow a2).toReal := by
      intro j hj
      have hle : 2 * j + 1 ≤ 2 * 2 ^ k0 := by
        have : 2 ^ (k0 - 1) ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by omega); omega
      have hrat : 2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 =
          ((2 * 2 ^ k0 - (2 * j + 1) : Nat) : ℝ) / ((2 ^ k0 : Nat) : ℝ) := by
        rw [Nat.cast_sub hle]; push_cast; field_simp
      rw [hrat]
      have h1 := DyadicHi.ofRat_sound (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0) (Nat.two_pow_pos k0)
      exact (pow_le_pow_left₀ (by positivity) h1 a2).trans (DyadicHi.pow_sound _ a2 ha2_lt')
    -- Apply `Finset.sum_le_sum` then `d_sumRange_sound` via `Finset.sum_le_sum`!
    have hsum1 : ∑ j ∈ Finset.range (2 ^ (k0 - 1)), (2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) ^ a2 ≤
        ∑ j ∈ Finset.range (2 ^ (k0 - 1)), ((DyadicHi.ofRat (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0)).pow a2).toReal :=
      Finset.sum_le_sum (fun j hj => hper j (Finset.mem_range.mp hj))
    exact hsum1.trans (d_sumRange_sound _ _ (fun _ => le_rfl) _)
  · refine (opt1Sum_ge3 k0 a2 (by omega)).trans ?_
    have hc : ((2 : ℝ) ^ a2 + (7 / 4 : ℝ) ^ a2 + (3 / 2 : ℝ) ^ a2 + (5 / 4 : ℝ) ^ a2) ≤ (d_opt1C a2).toReal := by
      simp only [isValidBack, Bool.or_eq_true, beq_iff_eq] at ha2
      rcases ha2 with (rfl | rfl) | rfl
      · exact (by norm_num : _ ≤ (4209 : ℝ) / (128 : ℝ)).trans (by simpa [d_opt1C] using DyadicHi.ofRat_sound 4209 128 (by decide))
      · exact (by norm_num : _ ≤ (15119 : ℝ) / (256 : ℝ)).trans (by simpa [d_opt1C] using DyadicHi.ofRat_sound 15119 256 (by decide))
      · exact (by norm_num : _ ≤ (819689 : ℝ) / (4096 : ℝ)).trans (by simpa [d_opt1C] using DyadicHi.ofRat_sound 819689 4096 (by decide))
    have hmul := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k0 - 3))
    rw [mul_comm ((2 : ℝ) ^ (k0 - 3)) (d_opt1C a2).toReal] at hmul
    exact hmul.trans (by simpa only [zpow_natCast] using DyadicHi.shift_sound (d_opt1C a2) ((k0 - 3 : Nat) : Int))

theorem d_opt2Sum_sound (k0 a2 : Nat) (ha2 : isValidBack a2 = true) : opt2Sum k0 a2 ≤ (d_opt2Sum k0 a2).toReal := by
  unfold d_opt2Sum; split_ifs with h8
  · unfold opt2Sum
    have ha2_lt : a2 < 4096 := by simp only [isValidBack, Bool.or_eq_true, beq_iff_eq] at ha2; omega
    have hsum1 : ∑ j ∈ Finset.range (2 ^ (k0 - 1)),
          ((2 : ℝ) ^ k0 / ((2 * j + 1 : Nat) : ℝ) + 1) * (2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) ^ a2 ≤
        ∑ j ∈ Finset.range (2 ^ (k0 - 1)),
          ((DyadicHi.ofRat (2 ^ k0 + (2 * j + 1)) (2 * j + 1)).mul
            ((DyadicHi.ofRat (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0)).pow a2)).toReal := by
      apply Finset.sum_le_sum; intro j hj
      have hjlt := Finset.mem_range.mp hj
      have hle : 2 * j + 1 ≤ 2 * 2 ^ k0 := by
        have : 2 ^ (k0 - 1) ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by omega); omega
      have hrat1 : (2 : ℝ) ^ k0 / ((2 * j + 1 : Nat) : ℝ) + 1 =
          ((2 ^ k0 + (2 * j + 1) : Nat) : ℝ) / ((2 * j + 1 : Nat) : ℝ) := by
        push_cast; field_simp
      have hrat2 : 2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 =
          ((2 * 2 ^ k0 - (2 * j + 1) : Nat) : ℝ) / ((2 ^ k0 : Nat) : ℝ) := by
        rw [Nat.cast_sub hle]; push_cast; field_simp
      rw [hrat1, hrat2]
      have hf1 := DyadicHi.ofRat_sound (2 ^ k0 + (2 * j + 1)) (2 * j + 1) (by omega)
      have hf2 := (pow_le_pow_left₀ (by positivity) (DyadicHi.ofRat_sound (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0) (Nat.two_pow_pos k0)) a2).trans (DyadicHi.pow_sound _ a2 ha2_lt)
      exact (mul_le_mul hf1 hf2 (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    exact hsum1.trans (d_sumRange_sound _ _ (fun _ => le_rfl) _)
  · have ha4 : 4 ≤ a2 := by simp only [isValidBack, Bool.or_eq_true, beq_iff_eq] at ha2; omega
    exact d_opt2Sum2_sound k0 a2 (by omega) ha4

-- Soundness of the per-potential `DyadicHi` constants
theorem fwd_consts_sound (a : Nat) (ha : isValidFwd a = true) :
    (fwdOfNat a).a = a ∧
    (fwdOfNat a).rho ≤ (d_rhoF a).toReal ∧
    (fwdOfNat a).rhoEO ≤ (d_rhoEO a).toReal ∧
    (fwdOfNat a).phi 1 1 ≤ (d_f11 a).toReal ∧
    (fwdOfNat a).phi 2 1 ≤ (d_f21 a).toReal := by
  simp only [isValidFwd, Bool.or_eq_true, beq_iff_eq] at ha
  rcases ha with ((rfl | rfl) | rfl) | rfl
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [fwdOfNat, fwdSpec4, rhoF4, d_rhoF] using DyadicHi.ofRat_sound 4178 10000 (by decide)
    · simpa [fwdOfNat, fwdSpec4, rhoEO4, d_rhoEO] using DyadicHi.ofRat_sound 4178 10000 (by decide)
    · exact phiF4_11_le.trans (by simpa [fwdOfNat, fwdSpec4, d_f11] using DyadicHi.ofRat_sound 83711161 10000000 (by decide))
    · exact phiF4_21_le.trans (by simpa [fwdOfNat, fwdSpec4, d_f21] using DyadicHi.ofRat_sound 382969 156250 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [fwdOfNat, fwdSpec5, rhoF5, d_rhoF] using DyadicHi.ofRat_sound 14331 50000 (by decide)
    · simpa [fwdOfNat, fwdSpec5, rhoEO5, d_rhoEO] using DyadicHi.ofRat_sound 25523 100000 (by decide)
    · exact phiF5_11_le.trans (by simpa [fwdOfNat, fwdSpec5, d_f11] using DyadicHi.ofRat_sound 21568541 3840000 (by decide))
    · exact phiF5_21_le.trans (by simpa [fwdOfNat, fwdSpec5, d_f21] using DyadicHi.ofRat_sound 305695253 243000000 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [fwdOfNat, fwdSpec7, rhoF7, d_rhoF] using DyadicHi.ofRat_sound 13763 100000 (by decide)
    · simpa [fwdOfNat, fwdSpec7, rhoEO7, d_rhoEO] using DyadicHi.ofRat_sound 6487 50000 (by decide)
    · exact phiF7_11_le.trans (by simpa [fwdOfNat, fwdSpec7, d_f11] using DyadicHi.ofRat_sound 23104807 3840000 (by decide))
    · exact phiF7_21_le.trans (by simpa [fwdOfNat, fwdSpec7, d_f21] using DyadicHi.ofRat_sound 356527757 486000000 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [fwdOfNat, fwdSpec9, rhoF9, d_rhoF] using DyadicHi.ofRat_sound 6743 100000 (by decide)
    · simpa [fwdOfNat, fwdSpec9, rhoEO9, d_rhoEO] using DyadicHi.ofRat_sound 409 6250 (by decide)
    · exact phiF9_11_le.trans (by simpa [fwdOfNat, fwdSpec9, d_f11] using DyadicHi.ofRat_sound 4320337 640000 (by decide))
    · exact phiF9_21_le.trans (by simpa [fwdOfNat, fwdSpec9, d_f21] using DyadicHi.ofRat_sound 416512637 972000000 (by decide))


theorem d_SA_sound (a k0 : Nat) (ha : isValidFwd a = true) (hk0 : k0 < 4096) :
    ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (fwdOfNat a).phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
      (d_SA a k0).toReal := by
  unfold d_SA
  by_cases c0 : a = 4 ∧ k0 = 2
  · rw [if_pos c0]; obtain ⟨rfl, rfl⟩ := c0
    have hfw : (fwdOfNat 4).phi = phiF4 := by simp [fwdOfNat, fwdSpec4]
    rw [hfw]; exact le_trans SAF4_2 (by simpa using DyadicHi.ofRat_sound 503093 625000 (by decide))
  rw [if_neg c0]
  by_cases c1 : a = 4 ∧ k0 = 3
  · rw [if_pos c1]; obtain ⟨rfl, rfl⟩ := c1
    have hfw : (fwdOfNat 4).phi = phiF4 := by simp [fwdOfNat, fwdSpec4]
    rw [hfw]; exact le_trans SAF4_3 (by simpa using DyadicHi.ofRat_sound 2552543 10000000 (by decide))
  rw [if_neg c1]
  by_cases c2 : a = 4 ∧ k0 = 4
  · rw [if_pos c2]; obtain ⟨rfl, rfl⟩ := c2
    have hfw : (fwdOfNat 4).phi = phiF4 := by simp [fwdOfNat, fwdSpec4]
    rw [hfw]; exact le_trans SAF4_4 (by simpa using DyadicHi.ofRat_sound 160073 2000000 (by decide))
  rw [if_neg c2]
  by_cases c3 : a = 5 ∧ k0 = 2
  · rw [if_pos c3]; obtain ⟨rfl, rfl⟩ := c3
    have hfw : (fwdOfNat 5).phi = phiF5 := by simp [fwdOfNat, fwdSpec5]
    rw [hfw]; exact le_trans SAF5_2 (by simpa using DyadicHi.ofRat_sound 151363309 500000000 (by decide))
  rw [if_neg c3]
  by_cases c4 : a = 5 ∧ k0 = 3
  · rw [if_pos c4]; obtain ⟨rfl, rfl⟩ := c4
    have hfw : (fwdOfNat 5).phi = phiF5 := by simp [fwdOfNat, fwdSpec5]
    rw [hfw]; exact le_trans SAF5_3 (by simpa using DyadicHi.ofRat_sound 17777243 250000000 (by decide))
  rw [if_neg c4]
  by_cases c5 : a = 5 ∧ k0 = 4
  · rw [if_pos c5]; obtain ⟨rfl, rfl⟩ := c5
    have hfw : (fwdOfNat 5).phi = phiF5 := by simp [fwdOfNat, fwdSpec5]
    rw [hfw]; exact le_trans SAF5_4 (by simpa using DyadicHi.ofRat_sound 16618701 1000000000 (by decide))
  rw [if_neg c5]
  by_cases c6 : a = 7 ∧ k0 = 2
  · rw [if_pos c6]; obtain ⟨rfl, rfl⟩ := c6
    have hfw : (fwdOfNat 7).phi = phiF7 := by simp [fwdOfNat, fwdSpec7]
    rw [hfw]; exact le_trans SAF7_2 (by simpa using DyadicHi.ofRat_sound 91145729 1000000000 (by decide))
  rw [if_neg c6]
  by_cases c7 : a = 7 ∧ k0 = 3
  · rw [if_pos c7]; obtain ⟨rfl, rfl⟩ := c7
    have hfw : (fwdOfNat 7).phi = phiF7 := by simp [fwdOfNat, fwdSpec7]
    rw [hfw]; exact le_trans SAF7_3 (by simpa using DyadicHi.ofRat_sound 11070559 1000000000 (by decide))
  rw [if_neg c7]
  by_cases c8 : a = 7 ∧ k0 = 4
  · rw [if_pos c8]; obtain ⟨rfl, rfl⟩ := c8
    have hfw : (fwdOfNat 7).phi = phiF7 := by simp [fwdOfNat, fwdSpec7]
    rw [hfw]; exact le_trans SAF7_4 (by simpa using DyadicHi.ofRat_sound 668249 500000000 (by decide))
  rw [if_neg c8]
  by_cases c9 : a = 9 ∧ k0 = 2
  · rw [if_pos c9]; obtain ⟨rfl, rfl⟩ := c9
    have hfw : (fwdOfNat 9).phi = phiF9 := by simp [fwdOfNat, fwdSpec9]
    rw [hfw]; exact le_trans SAF9_2 (by simpa using DyadicHi.ofRat_sound 5421183 200000000 (by decide))
  rw [if_neg c9]
  by_cases c10 : a = 9 ∧ k0 = 3
  · rw [if_pos c10]; obtain ⟨rfl, rfl⟩ := c10
    have hfw : (fwdOfNat 9).phi = phiF9 := by simp [fwdOfNat, fwdSpec9]
    rw [hfw]; exact le_trans SAF9_3 (by simpa using DyadicHi.ofRat_sound 334919 200000000 (by decide))
  rw [if_neg c10]
  by_cases c11 : a = 9 ∧ k0 = 4
  · rw [if_pos c11]; obtain ⟨rfl, rfl⟩ := c11
    have hfw : (fwdOfNat 9).phi = phiF9 := by simp [fwdOfNat, fwdSpec9]
    rw [hfw]; exact le_trans SAF9_4 (by simpa using DyadicHi.ofRat_sound 10259 100000000 (by decide))
  rw [if_neg c11]
  obtain ⟨_, _, hrEO, _, hf21⟩ := fwd_consts_sound a ha
  have hs := sum_pathsEO0_F (fwdOfNat a).phi (fwdOfNat a).rhoEO (fwdOfNat a).hrhoEO_nn (fwdOfNat a).heo0 (k0 - 1) 2 1
    (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one] at hs
  have hp := (pow_le_pow_left₀ (fwdOfNat a).hrhoEO_nn hrEO (k0 - 1)).trans (DyadicHi.pow_sound _ _ (by omega))
  exact hs.trans ((mul_le_mul hf21 hp (pow_nonneg (fwdOfNat a).hrhoEO_nn _) (DyadicHi.toReal_nonneg _)).trans
    (DyadicHi.mul_sound _ _))

theorem back_consts_sound (a2 : Nat) (ha2 : isValidBack a2 = true) :
    (backOfNat a2).fwd = fwdOfNat a2 ∧
    (backOfNat a2).rhoB ≤ (d_rhoB a2).toReal ∧
    (1 / (backOfNat a2).K) / (1 - (backOfNat a2).qL) ≤ (d_S2fac a2).toReal ∧
    (5 / 2 : ℝ) * (backOfNat a2).psiB 1 1 / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) ≤ (d_S3o1 a2).toReal ∧
    (3 : ℝ) * (backOfNat a2).psiB 1 1 / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) ≤ (d_S3o2 a2).toReal := by
  simp only [isValidBack, Bool.or_eq_true, beq_iff_eq] at ha2
  rcases ha2 with (rfl | rfl) | rfl
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [backOfNat, backSpec4, rhoB6, d_rhoB] using DyadicHi.ofRat_sound 19755 100000 (by decide)
    · exact (by unfold backOfNat backSpec4; norm_num : _ ≤ (200000 : ℝ) / (4187997 : ℝ)).trans (by simpa [d_S2fac] using DyadicHi.ofRat_sound 200000 4187997 (by decide))
    · have h1 : (5 / 2 : ℝ) * psiB6 1 1 / (1 - rhoB6 / (45 / 100)) ≤ (1945543603 : ℝ) / (250000000 : ℝ) := by
        have hp := psiB6_11_le; unfold rhoB6; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o1] using DyadicHi.ofRat_sound 1945543603 250000000 (by decide))
    · have h1 : (3 : ℝ) * psiB6 1 1 / (1 - rhoB6 / (45 / 100)) ≤ (4669304647 : ℝ) / (500000000 : ℝ) := by
        have hp := psiB6_11_le; unfold rhoB6; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o2] using DyadicHi.ofRat_sound 4669304647 500000000 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [backOfNat, backSpec5, rhoB7, d_rhoB] using DyadicHi.ofRat_sound 13797 100000 (by decide)
    · exact (by unfold backOfNat backSpec5; norm_num : _ ≤ (48 : ℝ) / (2975 : ℝ)).trans (by simpa [d_S2fac] using DyadicHi.ofRat_sound 48 2975 (by decide))
    · have h1 : (5 / 2 : ℝ) * psiB7 1 1 / (1 - rhoB7 / (37 / 100)) ≤ (1699786401 : ℝ) / (273238528 : ℝ) := by
        have hp := psiB7_11_le; unfold rhoB7; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o1] using DyadicHi.ofRat_sound 1699786401 273238528 (by decide))
    · have h1 : (3 : ℝ) * psiB7 1 1 / (1 - rhoB7 / (37 / 100)) ≤ (5099359203 : ℝ) / (683096320 : ℝ) := by
        have hp := psiB7_11_le; unfold rhoB7; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o2] using DyadicHi.ofRat_sound 5099359203 683096320 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [backOfNat, backSpec7, rhoB9, d_rhoB] using DyadicHi.ofRat_sound 1351 20000 (by decide)
    · exact (by unfold backOfNat backSpec7; norm_num : _ ≤ (76800 : ℝ) / (30471091 : ℝ)).trans (by simpa [d_S2fac] using DyadicHi.ofRat_sound 76800 30471091 (by decide))
    · have h1 : (5 / 2 : ℝ) * psiB9 1 1 / (1 - rhoB9 / (26 / 100)) ≤ (38612275 : ℝ) / (7554304 : ℝ) := by
        have hp := psiB9_11_le; unfold rhoB9; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o1] using DyadicHi.ofRat_sound 38612275 7554304 (by decide))
    · have h1 : (3 : ℝ) * psiB9 1 1 / (1 - rhoB9 / (26 / 100)) ≤ (23167365 : ℝ) / (3777152 : ℝ) := by
        have hp := psiB9_11_le; unfold rhoB9; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o2] using DyadicHi.ofRat_sound 23167365 3777152 (by decide))

/-! ### 10. Executable plan evaluator (`evalEnvTotal`) & master soundness theorem (`badStack_of_dyadic`) -/

inductive BadSEntry where
  | k0 (a1 a2 m e : Nat)
  | k1Red (a1 a2 m e : Nat)
  | opt1 (a1 a2 m e : Nat) (wb : Bool)
  | opt2 (a1 a2 m e : Nat)
  | triv
  deriving Repr, DecidableEq

def validEntry (S k0 : Nat) : BadSEntry → Bool
  | .k0 a1 a2 m _ => decide (k0 = 0 ∧ 1 + m ≤ S ∧ S ≤ 512) && isValidFwd a1 && isValidBack a2
  | .k1Red a1 a2 m _ => decide (k0 = 1 ∧ 1 ≤ S ∧ 1 + m ≤ S - 1 ∧ S ≤ 512) && isValidFwd a1 && isValidBack a2
  | .opt1 a1 a2 m _ _ => decide (2 ≤ k0 ∧ 2 * k0 + m ≤ S ∧ S ≤ 512) && isValidFwd a1 && isValidBack a2
  | .opt2 a1 a2 m _ => decide (2 ≤ k0 ∧ 2 * k0 + m ≤ S ∧ S ≤ 512) && isValidFwd a1 && isValidBack a2
  | .triv => true

def evalK0Zero (S a1 a2 m e : Nat) : DyadicHi :=
  let mb := S - (1 + m)
  let s1 := ((d_f21 a1).mul ((d_rhoF a1).pow m)).shift ((128 * (a1 - 2) : Nat) : Int)
  let s2 := ((d_S2fac a2).mul ((d_f21 a2).mul ((d_rhoF a2).pow m))).shift (((256 * (a2 - 1) : Nat) : Int) - (e : Int))
  let s3 := ((d_S3o1 a2).mul ((d_rhoB a2).pow mb)).shift (e : Int)
  (s1.add s2).add s3

def evalEntry (S k0 : Nat) : BadSEntry → DyadicHi
  | .k0 a1 a2 m e => evalK0Zero S a1 a2 m e
  | .k1Red a1 a2 m e => evalK0Zero (S - 1) a1 a2 m e
  | .opt1 a1 a2 m e wb =>
    let mb := S - (2 * k0 + m)
    let s1 := ((d_SA a1 k0).mul ((d_rhoF a1).pow m)).shift ((128 * (a1 - 2) : Nat) : Int)
    let s2p := if wb then ((d_f11 a2).mul (d_opt1Sum k0 a2)).shift (-((a2 * k0 : Nat) : Int))
               else (d_f21 a2).mul ((d_rhoEO a2).pow (k0 - 1))
    let s2 := ((d_S2fac a2).mul (s2p.mul ((d_rhoF a2).pow m))).shift (((256 * (a2 - 1) : Nat) : Int) - (e : Int))
    let s3 := ((d_S3o1 a2).mul ((d_rhoB a2).pow mb)).shift (e : Int)
    (s1.add s2).add s3
  | .opt2 a1 a2 m e =>
    let mb := S - (2 * k0 + m)
    let hfac := (d_H_odd k0).add (DyadicHi.one.shift (-1))
    let s1 := (hfac.mul ((d_powHalfHi (a1 - 2)).mul ((d_f11 a1).mul ((d_rhoF a1).pow m)))).shift
      (((128 * (a1 - 2) : Nat) : Int) - (((a1 - 1) * k0 : Nat) : Int))
    let s2 := ((d_S2fac a2).mul ((d_opt2Sum k0 a2).mul ((d_f11 a2).mul ((d_rhoF a2).pow m)))).shift
      (((256 * (a2 - 1) : Nat) : Int) - ((a2 * k0 : Nat) : Int) - (e : Int))
    let s3 := ((d_S3o2 a2).mul ((d_rhoB a2).pow mb)).shift (e : Int)
    (s1.add s2).add s3
  | .triv => DyadicHi.one.shift (-(k0 : Int))

def validPlanAux (S : Nat) : Nat → List BadSEntry → Bool
  | _, [] => true
  | k0, e :: es => validEntry S k0 e && validPlanAux S (k0 + 1) es

def evalPlanAux (S : Nat) : Nat → List BadSEntry → DyadicHi
  | k0, [] => DyadicHi.one.shift (-(k0 : Int))
  | k0, e :: es => (evalEntry S k0 e).add (evalPlanAux S (k0 + 1) es)

def d_dropBase : DyadicHi := ⟨1908630687, -26⟩

/-- Threshold exponent `t` for the `2^t * C * D ≤ p` split of a `BadDrop` step. -/
def dropT (i d : Nat) : Nat :=
  if i + d ≤ 255 then min 20 (255 - (i + d)) else min 20 ((262 - d - (2 * i) / 3 - 9) / 2)

/-- Per-step overrides of the threshold `t` (any `t` is sound, see `evalBadDropStepT_sound`). -/
def dropTTab : List (Nat × Nat × Nat × Nat) := [(56, 0, 0, 31), (58, 1, 2, 31), (59, 2, 1, 30), (61, 3, 2, 30), (62, 4, 1, 30), (64, 5, 2, 31), (65, 6, 1, 30), (67, 7, 2, 30), (68, 8, 1, 30), (70, 9, 2, 30), (71, 10, 1, 30), (73, 11, 2, 30), (74, 12, 1, 30), (76, 13, 2, 30), (77, 14, 1, 31), (79, 15, 2, 30), (80, 16, 1, 31), (82, 17, 2, 31), (83, 18, 1, 31), (85, 19, 2, 30), (86, 20, 1, 30), (87, 0, 0, 31), (88, 21, 2, 30), (89, 1, 2, 31), (89, 22, 1, 30), (90, 2, 1, 30), (91, 23, 2, 30), (92, 3, 2, 31), (92, 24, 1, 30), (93, 4, 1, 30), (94, 25, 2, 30), (95, 5, 2, 30), (95, 26, 1, 31), (96, 6, 1, 30), (97, 27, 2, 30), (98, 7, 2, 31), (98, 28, 1, 31), (99, 8, 1, 30), (100, 29, 2, 30), (101, 9, 2, 30), (101, 30, 1, 31), (102, 10, 1, 30), (103, 31, 2, 30), (104, 11, 2, 30), (105, 12, 1, 30), (105, 32, 2, 31), (106, 33, 1, 30), (107, 13, 2, 30), (108, 14, 1, 32), (108, 34, 2, 30), (109, 35, 1, 30), (110, 15, 2, 30), (111, 16, 1, 30), (111, 36, 2, 30), (112, 37, 1, 31), (113, 0, 0, 32), (113, 17, 2, 31), (114, 1, 1, 32), (114, 18, 1, 32), (114, 38, 2, 31), (115, 39, 1, 31), (116, 2, 2, 31), (116, 19, 2, 31), (117, 3, 1, 32), (117, 20, 1, 32), (117, 40, 2, 31), (118, 41, 1, 30), (119, 4, 2, 30), (119, 21, 2, 30), (120, 5, 1, 32), (120, 22, 1, 32), (120, 42, 2, 31), (121, 43, 1, 30), (122, 6, 2, 30), (122, 23, 2, 30), (123, 7, 1, 31), (123, 24, 1, 31), (123, 44, 2, 30), (124, 45, 1, 30), (125, 8, 2, 30), (125, 25, 2, 30), (126, 26, 1, 30), (126, 46, 2, 30), (127, 9, 2, 30), (127, 47, 1, 30), (128, 10, 1, 30), (128, 27, 2, 30), (129, 28, 1, 31), (129, 48, 2, 30), (130, 11, 2, 31), (130, 49, 1, 30), (131, 12, 1, 30), (131, 29, 2, 30), (132, 30, 1, 31), (132, 50, 2, 30), (133, 13, 2, 31), (133, 51, 1, 30), (134, 14, 1, 31), (134, 31, 2, 30), (135, 32, 1, 31), (135, 52, 2, 31), (136, 15, 2, 31), (136, 53, 1, 31), (137, 16, 1, 30), (137, 33, 2, 31), (138, 34, 1, 31), (138, 54, 2, 30), (139, 17, 2, 31), (139, 55, 1, 30), (140, 18, 1, 31), (140, 35, 2, 30), (141, 36, 1, 31), (141, 56, 2, 31), (142, 19, 2, 31), (142, 57, 1, 30), (143, 0, 0, 30), (143, 20, 1, 30), (143, 37, 2, 30), (144, 38, 1, 30), (144, 58, 2, 30), (145, 1, 2, 30), (145, 21, 2, 30), (145, 59, 1, 31), (146, 22, 1, 30), (146, 39, 2, 31), (147, 2, 2, 30), (147, 60, 2, 30), (148, 3, 1, 31), (148, 23, 2, 30), (148, 40, 2, 30), (148, 61, 1, 31), (149, 24, 1, 30), (149, 41, 1, 30), (150, 4, 2, 30), (150, 62, 2, 30), (151, 5, 1, 30), (151, 25, 2, 31), (151, 42, 2, 31), (151, 63, 1, 30), (152, 26, 1, 30), (152, 43, 1, 30), (153, 6, 2, 30), (153, 64, 2, 30), (154, 7, 1, 30), (154, 27, 2, 30), (154, 44, 2, 30), (154, 65, 1, 30), (155, 28, 1, 30), (155, 45, 1, 30), (156, 8, 2, 30), (156, 66, 2, 30), (157, 9, 1, 30), (157, 29, 2, 30), (157, 46, 2, 30), (157, 67, 1, 30), (158, 30, 1, 30), (158, 47, 1, 30), (159, 10, 2, 30), (159, 68, 2, 30), (160, 11, 1, 31), (160, 31, 2, 30), (160, 48, 2, 30), (160, 69, 1, 31), (161, 32, 1, 30), (161, 49, 1, 30), (162, 12, 2, 30), (162, 70, 2, 30), (163, 13, 1, 31), (163, 33, 2, 31), (163, 50, 2, 31), (163, 71, 1, 31), (164, 34, 1, 30), (164, 51, 1, 30), (165, 14, 2, 30), (165, 72, 2, 30), (166, 15, 1, 31), (166, 35, 2, 30), (166, 52, 2, 30), (167, 36, 1, 30), (167, 53, 1, 30), (167, 73, 2, 31), (168, 16, 2, 30), (168, 74, 1, 30), (169, 17, 1, 30), (169, 37, 2, 30), (169, 54, 2, 30), (170, 38, 1, 32), (170, 55, 1, 30), (170, 75, 2, 30), (171, 18, 2, 32), (171, 76, 1, 30), (172, 19, 1, 30), (172, 39, 2, 30), (172, 56, 2, 30), (173, 40, 1, 32), (173, 57, 1, 32), (173, 77, 2, 30), (174, 20, 2, 32), (174, 78, 1, 31), (175, 21, 1, 31), (175, 41, 2, 30), (175, 58, 2, 30), (176, 42, 1, 32), (176, 59, 1, 32), (176, 79, 2, 29), (177, 22, 2, 32), (177, 80, 1, 28), (178, 23, 1, 30), (178, 43, 2, 31), (178, 60, 2, 31), (179, 44, 1, 32), (179, 61, 1, 32), (179, 81, 2, 27), (180, 24, 2, 32), (180, 82, 1, 27), (181, 25, 1, 30), (181, 45, 2, 31), (181, 62, 2, 30), (182, 46, 1, 31), (182, 63, 1, 31), (182, 83, 2, 25), (183, 26, 2, 31), (183, 84, 1, 25), (184, 47, 2, 30), (184, 64, 2, 30), (185, 27, 2, 30), (185, 65, 1, 30), (185, 85, 2, 23), (186, 28, 1, 30), (186, 48, 2, 30), (186, 86, 1, 23), (187, 49, 1, 30), (187, 66, 2, 30), (188, 29, 2, 30), (188, 67, 1, 31), (188, 87, 2, 21), (189, 30, 1, 30), (189, 50, 2, 31), (189, 88, 1, 21), (190, 51, 1, 30), (190, 68, 2, 30), (191, 31, 2, 30), (191, 69, 1, 30), (191, 89, 2, 19), (192, 32, 1, 30), (192, 52, 2, 30), (192, 90, 1, 19), (193, 53, 1, 30), (193, 70, 2, 28), (194, 33, 2, 30), (194, 71, 1, 27), (194, 91, 2, 17), (195, 34, 1, 31), (195, 54, 2, 30), (195, 92, 1, 17), (196, 55, 1, 31), (196, 72, 2, 26), (197, 35, 2, 31), (197, 73, 1, 25), (197, 93, 2, 15), (198, 36, 1, 31), (198, 56, 2, 31), (198, 94, 1, 15), (199, 57, 1, 30), (199, 74, 2, 24), (200, 37, 2, 30), (200, 75, 1, 23), (200, 95, 2, 13), (201, 38, 1, 31), (201, 58, 2, 30), (201, 96, 1, 13), (202, 59, 1, 30), (202, 76, 2, 22), (203, 39, 2, 30), (203, 77, 1, 21), (203, 97, 2, 11), (204, 40, 1, 31), (204, 60, 2, 29), (204, 98, 1, 11), (205, 61, 1, 28), (205, 78, 2, 20), (206, 41, 2, 30), (206, 99, 2, 9), (207, 42, 1, 30), (207, 62, 2, 27), (207, 79, 2, 19), (207, 100, 1, 9), (208, 63, 1, 27), (208, 80, 1, 18), (209, 43, 2, 30), (209, 101, 2, 7), (210, 44, 1, 31), (210, 64, 2, 25), (210, 81, 2, 17), (210, 102, 1, 7), (211, 65, 1, 25), (211, 82, 1, 16), (212, 45, 2, 31), (212, 103, 2, 5), (213, 46, 1, 31), (213, 66, 2, 23), (213, 83, 2, 15), (213, 104, 1, 5), (214, 67, 1, 23), (214, 84, 1, 14), (215, 47, 2, 31), (215, 105, 2, 3), (216, 48, 1, 31), (216, 68, 2, 22), (216, 85, 2, 13), (217, 69, 1, 21), (217, 86, 1, 12), (217, 106, 2, 2), (218, 49, 2, 29), (218, 107, 1, 1), (219, 50, 1, 29), (219, 70, 2, 20), (219, 87, 2, 11), (220, 71, 1, 19), (220, 88, 1, 10), (221, 51, 2, 28), (222, 52, 1, 27), (222, 72, 2, 18), (222, 89, 2, 9), (223, 73, 1, 17), (223, 90, 1, 8), (224, 53, 2, 26), (225, 54, 1, 26), (225, 74, 2, 16), (225, 91, 2, 7), (226, 75, 1, 15), (226, 92, 1, 6), (227, 55, 2, 24), (228, 56, 1, 24), (228, 76, 2, 14), (228, 93, 2, 5), (229, 77, 1, 13), (229, 94, 1, 4), (230, 57, 2, 22), (231, 58, 1, 22), (231, 78, 2, 12), (231, 95, 2, 3), (232, 79, 1, 11), (232, 96, 1, 2), (233, 59, 2, 20), (234, 60, 1, 20), (234, 80, 2, 10), (234, 97, 2, 1), (235, 81, 1, 9), (236, 61, 2, 18), (237, 62, 1, 18), (237, 82, 2, 8), (238, 83, 1, 7), (239, 63, 2, 16), (240, 64, 1, 16), (240, 84, 2, 6), (242, 65, 2, 14), (242, 85, 2, 4), (243, 86, 1, 4), (244, 66, 2, 13), (245, 67, 1, 12), (245, 87, 2, 2), (246, 88, 1, 2), (247, 68, 2, 11), (248, 69, 1, 10), (250, 70, 2, 9), (251, 71, 1, 8), (253, 72, 2, 7), (254, 73, 1, 6), (256, 74, 2, 5), (257, 75, 1, 4), (259, 76, 2, 3), (260, 77, 1, 2), (262, 78, 2, 1)]

def dropTg (i d g : Nat) : Nat :=
  match dropTTab.find? (fun x => x.1 == i && x.2.1 == d && x.2.2.1 == g) with
  | some x => x.2.2.2
  | none => dropT i d

def evalBadDropStepT (i d t g : Nat) : DyadicHi :=
  let c : DyadicHi := d_dropBase.mul ⟨2 ^ t + 1, -(t : Int)⟩
  let d1 := (c.mul (d_rhoF3.pow (i - 2 - g))).shift ((d : Int) - (g : Int))
  let d1_tail := DyadicHi.one.shift (-(if d < i / 2 then ((i - d : Nat) : Int) else ((i / 2 + 1 : Nat) : Int)))
  let d2 := if i + d + t ≤ 255 then DyadicHi.zero else
    (DyadicHi.ofRat ((565153 + 79065 * (i - g)) + (799556 + 158130 * (i - g)) * 4 ^ g) (176400 * 4 ^ g)).shift ((2 * d : Int) - 256 + (t : Int))
  (d1.add d1_tail).add d2

/-- `j` is a drop index checked by `GoodStack`. -/
def dropChecked (S : Nat) (pw : Nat → Nat) (j : Nat) : Prop :=
  1 ≤ j ∧ j < S ∧ pw j < (if j = 0 then 258 else pw (j - 1)) ∧ pw j < S - j + 1

/-- The previous checked drop `i - g` has width `pw i + 1`, so a first violation at `i` forces `g` `E` steps. -/
def gapOK (S : Nat) (pw : Nat → Nat) (i d g : Nat) : Prop :=
  g + 2 ≤ i ∧ 1 ≤ d ∧ 2 * min d (i / 2) + g ≤ i ∧ pw (i - g) = pw i + 1 ∧ dropChecked S pw (i - g)

def gapOKb (S : Nat) (pw : Nat → Nat) (i d g : Nat) : Bool :=
  decide (g + 2 ≤ i ∧ 1 ≤ d ∧ 2 * min d (i / 2) + g ≤ i ∧ pw (i - g) = pw i + 1 ∧
    (1 ≤ i - g ∧ i - g < S ∧ pw (i - g) < (if i - g = 0 then 258 else pw (i - g - 1)) ∧ pw (i - g) < S - (i - g) + 1))

theorem gapOKb_spec {S : Nat} {pw : Nat → Nat} {i d g : Nat} (h : gapOKb S pw i d g = true) : gapOK S pw i d g := by
  unfold gapOKb at h; unfold gapOK dropChecked; simpa using h

def dropGap (S : Nat) (pw : Nat → Nat) (i d : Nat) : Nat :=
  if gapOKb S pw i d 1 then 1 else if gapOKb S pw i d 2 then 2 else if gapOKb S pw i d 3 then 3 else 0

theorem dropGap_spec (S : Nat) (pw : Nat → Nat) (i d : Nat) :
    dropGap S pw i d = 0 ∨ (1 ≤ dropGap S pw i d ∧ gapOK S pw i d (dropGap S pw i d)) := by
  unfold dropGap
  split_ifs with h1 h2 h3
  · exact Or.inr ⟨le_rfl, gapOKb_spec h1⟩
  · exact Or.inr ⟨by norm_num, gapOKb_spec h2⟩
  · exact Or.inr ⟨by norm_num, gapOKb_spec h3⟩
  · exact Or.inl rfl

def evalBadDropStep (S : Nat) (pw : Nat → Nat) (i d : Nat) : DyadicHi :=
  evalBadDropStepT i d (dropTg i d (dropGap S pw i d)) (dropGap S pw i d)

def evalBadDropRange (S : Nat) (pw : Nat → Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 =>
    let acc := evalBadDropRange S pw n
    if 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 then
      acc.add (evalBadDropStep S pw n (257 - pw n))
    else acc

def evalEnvTotal (S : Nat) (pw : Nat → Nat) (plan : List BadSEntry) : DyadicHi :=
  (evalPlanAux S 0 plan).add (evalBadDropRange S pw S)

-- Soundness of `evalK0Zero`, `evalEntry`, `evalBadDropStep`, and `badStack_of_dyadic`
theorem evalK0Zero_sound (S a1 a2 m e : Nat)
    (hS : S ≤ 512) (hm : 1 + m ≤ S) (ha1 : isValidFwd a1 = true) (ha2 : isValidBack a2 = true) :
    ((BadS_k0 S 0).card : ℝ) ≤ (evalK0Zero S a1 a2 m e).toReal * (2 : ℝ) ^ 256 := by
  have hb := badS_k0_zero_gen (fwdOfNat a1) (backOfNat a2) S m e hS hm
  obtain ⟨ha1_eq, hrF1, _, _, hf21_1⟩ := fwd_consts_sound a1 ha1
  obtain ⟨ha2_eq, hrF2, _, _, hf21_2⟩ := fwd_consts_sound a2 (by simp only [isValidBack, isValidFwd, Bool.or_eq_true, beq_iff_eq] at ha2 ⊢; omega)
  obtain ⟨hbfwd, hrB, hS2f, hS3f, _⟩ := back_consts_sound a2 ha2
  rw [hbfwd, ha1_eq, ha2_eq] at hb
  have hm_lt : m < 4096 := by omega
  have hmb_lt : S - (1 + m) < 4096 := by omega
  have h1 : (2 : ℝ) ^ (128 * (a1 - 2)) * (fwdOfNat a1).phi 2 1 * (fwdOfNat a1).rho ^ m ≤
      (((d_f21 a1).mul ((d_rhoF a1).pow m)).shift ((128 * (a1 - 2) : Nat) : Int)).toReal := by
    have hp := (pow_le_pow_left₀ (fwdOfNat a1).hrho_nn hrF1 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have hmul := (mul_le_mul hf21_1 hp (pow_nonneg (fwdOfNat a1).hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ (128 * (a1 - 2)))]
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans
      (by simpa only [zpow_natCast] using DyadicHi.shift_sound _ ((128 * (a1 - 2) : Nat) : Int))
  have h2 : (1 / (backOfNat a2).K) * (2 : ℝ) ^ (256 * (a2 - 1)) * (fwdOfNat a2).phi 2 1 * (fwdOfNat a2).rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e ≤
      (((d_S2fac a2).mul ((d_f21 a2).mul ((d_rhoF a2).pow m))).shift (((256 * (a2 - 1) : Nat) : Int) - (e : Int))).toReal := by
    have hp := (pow_le_pow_left₀ (fwdOfNat a2).hrho_nn hrF2 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have h1' := (mul_le_mul hf21_2 hp (pow_nonneg (fwdOfNat a2).hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h2' := (mul_le_mul hS2f h1' (mul_nonneg ((fwdOfNat a2).hpos 2 1 (by norm_num) (by norm_num)).le (pow_nonneg (fwdOfNat a2).hrho_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (1 / (backOfNat a2).K) * (2 : ℝ) ^ (256 * (a2 - 1)) * (fwdOfNat a2).phi 2 1 * (fwdOfNat a2).rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e =
        ((1 / (backOfNat a2).K) / (1 - (backOfNat a2).qL) * ((fwdOfNat a2).phi 2 1 * (fwdOfNat a2).rho ^ m)) *
          (2 : ℝ) ^ (((256 * (a2 - 1) : Nat) : Int) - (e : Int)) := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h2' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have h3 : (5 / 2 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (1 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e ≤
      (((d_S3o1 a2).mul ((d_rhoB a2).pow (S - (1 + m)))).shift (e : Int)).toReal := by
    have hp := (pow_le_pow_left₀ (backOfNat a2).hrhoB_nn hrB (S - (1 + m))).trans (DyadicHi.pow_sound _ _ hmb_lt)
    have h1' := (mul_le_mul hS3f hp (pow_nonneg (backOfNat a2).hrhoB_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (5 / 2 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (1 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e =
        (((5 / 2 : ℝ) * (backOfNat a2).psiB 1 1 / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL)) * (backOfNat a2).rhoB ^ (S - (1 + m))) * (2 : ℝ) ^ (e : Int) := by
      rw [zpow_natCast]; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h1' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hsum : _ ≤ (evalK0Zero S a1 a2 m e).toReal :=
    (add_le_add ((add_le_add h1 h2).trans (DyadicHi.add_sound _ _)) h3).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

theorem evalEntry_sound (S k0 : Nat) (ent : BadSEntry) (hv : validEntry S k0 ent = true) :
    ((BadS_k0 S k0).card : ℝ) ≤ (evalEntry S k0 ent).toReal * (2 : ℝ) ^ 256 := by
  cases ent with
  | k0 a1 a2 m e =>
    simp only [validEntry, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨rfl, hm, hS⟩, ha1⟩, ha2⟩
    exact evalK0Zero_sound S a1 a2 m e hS hm ha1 ha2
  | k1Red a1 a2 m e =>
    simp only [validEntry, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨rfl, hS1, hm, hS⟩, ha1⟩, ha2⟩
    have hr : ((BadS_k0 S 1).card : ℝ) ≤ ((BadS_k0 (S - 1) 0).card : ℝ) := by exact_mod_cast badS_k0_one_reduce S hS1
    exact hr.trans (evalK0Zero_sound (S - 1) a1 a2 m e (by omega) hm ha1 ha2)
  | opt1 a1 a2 m e wb =>
    simp only [validEntry, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hk0, ht, hS⟩, ha1⟩, ha2⟩
    have hb := badS_k0_opt1_gen (fwdOfNat a1) (backOfNat a2) S k0 m e wb hS hk0 ht
    obtain ⟨ha1_eq, hrF1, hrEO1, _, hf21_1⟩ := fwd_consts_sound a1 ha1
    obtain ⟨ha2_eq, hrF2, hrEO2, hf11_2, hf21_2⟩ := fwd_consts_sound a2 (by simp only [isValidBack, isValidFwd, Bool.or_eq_true, beq_iff_eq] at ha2 ⊢; omega)
    obtain ⟨hbfwd, hrB, hS2f, hS3f, _⟩ := back_consts_sound a2 ha2
    rw [hbfwd, ha1_eq, ha2_eq] at hb
    have h1 : (2 : ℝ) ^ (128 * (a1 - 2)) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (fwdOfNat a1).phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum * (fwdOfNat a1).rho ^ m ≤
        (((d_SA a1 k0).mul ((d_rhoF a1).pow m)).shift ((128 * (a1 - 2) : Nat) : Int)).toReal := by
      have hSA := d_SA_sound a1 k0 ha1 (by omega)
      have hSAnn : (0 : ℝ) ≤ ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (fwdOfNat a1).phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum := by
        apply List.sum_nonneg; intro y hy
        obtain ⟨γ1, _, rfl⟩ := List.mem_map.mp hy
        have hp := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
        exact ((fwdOfNat a1).hpos _ _ (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)).le
      have hp2 := (pow_le_pow_left₀ (fwdOfNat a1).hrho_nn hrF1 m).trans (DyadicHi.pow_sound _ _ (by omega))
      have h12 := (mul_le_mul hSA hp2 (pow_nonneg (fwdOfNat a1).hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hrew : (2 : ℝ) ^ (128 * (a1 - 2)) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (fwdOfNat a1).phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum * (fwdOfNat a1).rho ^ m =
          (((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (fwdOfNat a1).phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum * (fwdOfNat a1).rho ^ m) * (2 : ℝ) ^ ((128 * (a1 - 2) : Nat) : Int) := by
        rw [zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right h12 (by positivity)).trans (DyadicHi.shift_sound _ _)
    set s2pD : DyadicHi := if wb then ((d_f11 a2).mul (d_opt1Sum k0 a2)).shift (-((a2 * k0 : Nat) : Int))
                           else (d_f21 a2).mul ((d_rhoEO a2).pow (k0 - 1))
    have hs2p : (if wb then (fwdOfNat a2).phi 1 1 * opt1Sum k0 a2 / (2 : ℝ) ^ (a2 * k0)
                 else (fwdOfNat a2).phi 2 1 * (fwdOfNat a2).rhoEO ^ (k0 - 1)) ≤ s2pD.toReal := by
      dsimp only [s2pD]; cases wb
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hp := (pow_le_pow_left₀ (fwdOfNat a2).hrhoEO_nn hrEO2 (k0 - 1)).trans (DyadicHi.pow_sound _ _ (by omega))
        exact (mul_le_mul hf21_2 hp (pow_nonneg (fwdOfNat a2).hrhoEO_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      · simp only [↓reduceIte]
        have ho1 := d_opt1Sum_sound k0 a2 ha2
        have ho1_nn : 0 ≤ opt1Sum k0 a2 := Finset.sum_nonneg (fun j hj => by
          have hjlt := Finset.mem_range.mp hj
          have hlt : 2 * j + 1 ≤ 2 ^ k0 := by rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
          have : ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
          exact pow_nonneg (by linarith) _)
        have hm := (mul_le_mul hf11_2 ho1 ho1_nn (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
        have hrew : (fwdOfNat a2).phi 1 1 * opt1Sum k0 a2 / (2 : ℝ) ^ (a2 * k0) =
            ((fwdOfNat a2).phi 1 1 * opt1Sum k0 a2) * (2 : ℝ) ^ (-((a2 * k0 : Nat) : Int)) := by
          rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
        rw [hrew]; exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (DyadicHi.shift_sound _ _)
    have hs2p_nn : 0 ≤ (if wb then (fwdOfNat a2).phi 1 1 * opt1Sum k0 a2 / (2 : ℝ) ^ (a2 * k0)
                        else (fwdOfNat a2).phi 2 1 * (fwdOfNat a2).rhoEO ^ (k0 - 1)) := by
      cases wb
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_nonneg ((fwdOfNat a2).hpos 2 1 (by norm_num) (by norm_num)).le (pow_nonneg (fwdOfNat a2).hrhoEO_nn _)
      · simp only [↓reduceIte]
        have h11 := ((fwdOfNat a2).hpos 1 1 (by norm_num) (by norm_num)).le
        have ho1_nn : 0 ≤ opt1Sum k0 a2 := Finset.sum_nonneg (fun j hj => by
          have hjlt := Finset.mem_range.mp hj
          have hlt : 2 * j + 1 ≤ 2 ^ k0 := by rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
          have : ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
          exact pow_nonneg (by linarith) _)
        positivity
    have h2 : (1 / (backOfNat a2).K) * (2 : ℝ) ^ (256 * (a2 - 1)) *
        (if wb then (fwdOfNat a2).phi 1 1 * opt1Sum k0 a2 / (2 : ℝ) ^ (a2 * k0)
         else (fwdOfNat a2).phi 2 1 * (fwdOfNat a2).rhoEO ^ (k0 - 1)) * (fwdOfNat a2).rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e ≤
        (((d_S2fac a2).mul (s2pD.mul ((d_rhoF a2).pow m))).shift (((256 * (a2 - 1) : Nat) : Int) - (e : Int))).toReal := by
      have hp := (pow_le_pow_left₀ (fwdOfNat a2).hrho_nn hrF2 m).trans (DyadicHi.pow_sound _ _ (by omega))
      have hm1 := (mul_le_mul hs2p hp (pow_nonneg (fwdOfNat a2).hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hm2 := (mul_le_mul hS2f hm1 (mul_nonneg hs2p_nn (pow_nonneg (fwdOfNat a2).hrho_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hrew : (1 / (backOfNat a2).K) * (2 : ℝ) ^ (256 * (a2 - 1)) *
          (if wb then (fwdOfNat a2).phi 1 1 * opt1Sum k0 a2 / (2 : ℝ) ^ (a2 * k0)
           else (fwdOfNat a2).phi 2 1 * (fwdOfNat a2).rhoEO ^ (k0 - 1)) * (fwdOfNat a2).rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e =
          (((1 / (backOfNat a2).K) / (1 - (backOfNat a2).qL)) *
            ((if wb then (fwdOfNat a2).phi 1 1 * opt1Sum k0 a2 / (2 : ℝ) ^ (a2 * k0)
              else (fwdOfNat a2).phi 2 1 * (fwdOfNat a2).rhoEO ^ (k0 - 1)) * (fwdOfNat a2).rho ^ m)) *
            (2 : ℝ) ^ (((256 * (a2 - 1) : Nat) : Int) - (e : Int)) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hm2 (by positivity)).trans (DyadicHi.shift_sound _ _)
    have h3 : (5 / 2 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (2 * k0 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e ≤
        (((d_S3o1 a2).mul ((d_rhoB a2).pow (S - (2 * k0 + m)))).shift (e : Int)).toReal := by
      have hp := (pow_le_pow_left₀ (backOfNat a2).hrhoB_nn hrB (S - (2 * k0 + m))).trans (DyadicHi.pow_sound _ _ (by omega))
      have hm1 := (mul_le_mul hS3f hp (pow_nonneg (backOfNat a2).hrhoB_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hrew : (5 / 2 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (2 * k0 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e =
          (((5 / 2 : ℝ) * (backOfNat a2).psiB 1 1 / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL)) * (backOfNat a2).rhoB ^ (S - (2 * k0 + m))) * (2 : ℝ) ^ (e : Int) := by
        rw [zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans (DyadicHi.shift_sound _ _)
    have hsum : _ ≤ (evalEntry S k0 (.opt1 a1 a2 m e wb)).toReal :=
      (add_le_add ((add_le_add h1 h2).trans (DyadicHi.add_sound _ _)) h3).trans (DyadicHi.add_sound _ _)
    exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))
  | opt2 a1 a2 m e =>
    simp only [validEntry, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hk0, ht, hS⟩, ha1⟩, ha2⟩
    have hb := badS_k0_opt2_gen (fwdOfNat a1) (backOfNat a2) S k0 m e hS hk0 ht
    obtain ⟨ha1_eq, hrF1, _, hf11_1, _⟩ := fwd_consts_sound a1 ha1
    obtain ⟨ha2_eq, hrF2, _, hf11_2, _⟩ := fwd_consts_sound a2 (by simp only [isValidBack, isValidFwd, Bool.or_eq_true, beq_iff_eq] at ha2 ⊢; omega)
    obtain ⟨hbfwd, hrB, hS2f, _, hS3f⟩ := back_consts_sound a2 ha2
    rw [hbfwd, ha1_eq, ha2_eq] at hb
    have h1 : (H_odd k0 + 1 / 2) * powHalfHi (a1 - 2) * (2 : ℝ) ^ (128 * (a1 - 2)) / (2 : ℝ) ^ ((a1 - 1) * k0) *
        (fwdOfNat a1).phi 1 1 * (fwdOfNat a1).rho ^ m ≤
        ((((d_H_odd k0).add (DyadicHi.one.shift (-1))).mul
          ((d_powHalfHi (a1 - 2)).mul ((d_f11 a1).mul ((d_rhoF a1).pow m)))).shift
          (((128 * (a1 - 2) : Nat) : Int) - (((a1 - 1) * k0 : Nat) : Int))).toReal := by
      have hh : H_odd k0 + 1 / 2 ≤ ((d_H_odd k0).add (DyadicHi.one.shift (-1))).toReal := by
        have hhalf : (1 / 2 : ℝ) ≤ (DyadicHi.one.shift (-1)).toReal := by
          have := DyadicHi.shift_sound DyadicHi.one (-1); norm_num [DyadicHi.toReal_one] at this; exact this
        exact (add_le_add (d_H_odd_sound k0) hhalf).trans (DyadicHi.add_sound _ _)
      have hp1 := (pow_le_pow_left₀ (fwdOfNat a1).hrho_nn hrF1 m).trans (DyadicHi.pow_sound _ _ (by omega))
      have hm1 := (mul_le_mul hf11_1 hp1 (pow_nonneg (fwdOfNat a1).hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hm2 := (mul_le_mul (d_powHalfHi_sound (a1 - 2)) hm1 (mul_nonneg ((fwdOfNat a1).hpos 1 1 (by norm_num) (by norm_num)).le (pow_nonneg (fwdOfNat a1).hrho_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hm3 := (mul_le_mul hh hm2 (mul_nonneg (powHalfHi_pos _).le (mul_nonneg ((fwdOfNat a1).hpos 1 1 (by norm_num) (by norm_num)).le (pow_nonneg (fwdOfNat a1).hrho_nn m))) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hrew : (H_odd k0 + 1 / 2) * powHalfHi (a1 - 2) * (2 : ℝ) ^ (128 * (a1 - 2)) / (2 : ℝ) ^ ((a1 - 1) * k0) *
          (fwdOfNat a1).phi 1 1 * (fwdOfNat a1).rho ^ m =
          ((H_odd k0 + 1 / 2) * (powHalfHi (a1 - 2) * ((fwdOfNat a1).phi 1 1 * (fwdOfNat a1).rho ^ m))) *
            (2 : ℝ) ^ (((128 * (a1 - 2) : Nat) : Int) - (((a1 - 1) * k0 : Nat) : Int)) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hm3 (by positivity)).trans (DyadicHi.shift_sound _ _)
    have h2 : (1 / (backOfNat a2).K) * opt2Sum k0 a2 * (2 : ℝ) ^ (256 * (a2 - 1)) / (2 : ℝ) ^ (a2 * k0) *
        (fwdOfNat a2).phi 1 1 * (fwdOfNat a2).rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e ≤
        (((d_S2fac a2).mul ((d_opt2Sum k0 a2).mul ((d_f11 a2).mul ((d_rhoF a2).pow m)))).shift
          (((256 * (a2 - 1) : Nat) : Int) - ((a2 * k0 : Nat) : Int) - (e : Int))).toReal := by
      have ho2 := d_opt2Sum_sound k0 a2 ha2
      have ho2_nn : 0 ≤ opt2Sum k0 a2 := Finset.sum_nonneg (fun j hj => by
        have hjlt := Finset.mem_range.mp hj
        have hlt : 2 * j + 1 ≤ 2 ^ k0 := by rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
        have : ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
        exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
      have hp := (pow_le_pow_left₀ (fwdOfNat a2).hrho_nn hrF2 m).trans (DyadicHi.pow_sound _ _ (by omega))
      have hm1 := (mul_le_mul hf11_2 hp (pow_nonneg (fwdOfNat a2).hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hm2 := (mul_le_mul ho2 hm1 (mul_nonneg ((fwdOfNat a2).hpos 1 1 (by norm_num) (by norm_num)).le (pow_nonneg (fwdOfNat a2).hrho_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hm3 := (mul_le_mul hS2f hm2 (mul_nonneg ho2_nn (mul_nonneg ((fwdOfNat a2).hpos 1 1 (by norm_num) (by norm_num)).le (pow_nonneg (fwdOfNat a2).hrho_nn m))) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hrew : (1 / (backOfNat a2).K) * opt2Sum k0 a2 * (2 : ℝ) ^ (256 * (a2 - 1)) / (2 : ℝ) ^ (a2 * k0) *
          (fwdOfNat a2).phi 1 1 * (fwdOfNat a2).rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e =
          (((1 / (backOfNat a2).K) / (1 - (backOfNat a2).qL)) * (opt2Sum k0 a2 * ((fwdOfNat a2).phi 1 1 * (fwdOfNat a2).rho ^ m))) *
            (2 : ℝ) ^ (((256 * (a2 - 1) : Nat) : Int) - ((a2 * k0 : Nat) : Int) - (e : Int)) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hm3 (by positivity)).trans (DyadicHi.shift_sound _ _)
    have h3 : (3 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (2 * k0 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e ≤
        (((d_S3o2 a2).mul ((d_rhoB a2).pow (S - (2 * k0 + m)))).shift (e : Int)).toReal := by
      have hp := (pow_le_pow_left₀ (backOfNat a2).hrhoB_nn hrB (S - (2 * k0 + m))).trans (DyadicHi.pow_sound _ _ (by omega))
      have hm1 := (mul_le_mul hS3f hp (pow_nonneg (backOfNat a2).hrhoB_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hrew : (3 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (2 * k0 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e =
          (((3 : ℝ) * (backOfNat a2).psiB 1 1 / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL)) * (backOfNat a2).rhoB ^ (S - (2 * k0 + m))) * (2 : ℝ) ^ (e : Int) := by
        rw [zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans (DyadicHi.shift_sound _ _)
    have hsum : _ ≤ (evalEntry S k0 (.opt2 a1 a2 m e)).toReal :=
      (add_le_add ((add_le_add h1 h2).trans (DyadicHi.add_sound _ _)) h3).trans (DyadicHi.add_sound _ _)
    exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))
  | triv =>
    have hsub : BadS_k0 S k0 ⊆ (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ k0 ∣ x) := fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2.1⟩
    have hc : ((BadS_k0 S k0).card : ℝ) ≤ (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (tail_k0_ge k0)
    have hsh : (1 / (2 : ℝ) ^ k0) ≤ (DyadicHi.one.shift (-(k0 : Int))).toReal := by
      have := DyadicHi.shift_sound DyadicHi.one (-(k0 : Int))
      simpa only [DyadicHi.toReal_one, one_mul, zpow_neg, zpow_natCast, one_div] using this
    exact hc.trans ((mul_le_mul_of_nonneg_right hsh (by positivity)).trans_eq' (by ring))

theorem sum_lin_geom_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : Nat) :
    ∑ j ∈ Finset.range N, (a + b * (j : ℝ)) * r ^ j ≤ a / (1 - r) + b * r / (1 - r) ^ 2 := by
  have h1r : 1 - r ≠ 0 := by linarith
  have htel : ∀ j : Nat, (a + b * (j : ℝ)) * r ^ j =
      ((a + b * (j : ℝ)) * r ^ j / (1 - r) + b * r ^ (j + 1) / (1 - r) ^ 2) -
      ((a + b * ((j + 1 : Nat) : ℝ)) * r ^ (j + 1) / (1 - r) + b * r ^ (j + 1 + 1) / (1 - r) ^ 2) := by
    intro j; push_cast; rw [pow_succ, pow_succ]; field_simp [h1r]; ring
  rw [Finset.sum_congr rfl (fun j _ => htel j)]
  rw [Finset.sum_range_sub' (fun j => (a + b * (j : ℝ)) * r ^ j / (1 - r) + b * r ^ (j + 1) / (1 - r) ^ 2) N]
  have h0 : (a + b * ((0 : Nat) : ℝ)) * r ^ 0 / (1 - r) + b * r ^ (0 + 1) / (1 - r) ^ 2 =
      a / (1 - r) + b * r / (1 - r) ^ 2 := by
    simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one, zero_add, pow_one]
  rw [h0]
  have hnn : 0 ≤ (a + b * (N : ℝ)) * r ^ N / (1 - r) + b * r ^ (N + 1) / (1 - r) ^ 2 := by
    have : 0 < 1 - r := by linarith
    positivity
  linarith

theorem H_odd_ge4 (k0 : Nat) (hk : 4 ≤ k0) :
    H_odd k0 ≤ H_odd 4 + (5 / 12 : ℝ) * ((k0 - 4 : Nat) : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := H_odd_step (k0 := 4 + j) (by omega)
    rw [show 4 + j - 4 = j by omega] at ih
    rw [show 4 + (j + 1) - 4 = j + 1 by omega, show 4 + (j + 1) = 4 + j + 1 by omega]
    push_cast; linarith


theorem sum_Icc_split_first (f : ℕ → ℝ) (a K : ℕ) :
    ∑ k ∈ Finset.Icc a K, f k = (if a ≤ K then f a else 0) + ∑ k ∈ Finset.Icc (a + 1) K, f k := by
  split_ifs with h
  · rw [← Finset.sum_insert (by simp), show insert a (Finset.Icc (a + 1) K) = Finset.Icc a K by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
  · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]; simp

theorem H_odd_ge8b (k0 : Nat) (hk : 8 ≤ k0) :
    H_odd k0 ≤ H_odd 8 + (5 / 12 : ℝ) * ((k0 - 8 : Nat) : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := H_odd_step (k0 := 8 + j) (by omega)
    rw [show 8 + j - 8 = j by omega] at ih
    rw [show 8 + (j + 1) - 8 = j + 1 by omega, show 8 + (j + 1) = 8 + j + 1 by omega]
    push_cast; linarith

theorem sum_H_odd_drop_tail4_le (kmax : Nat) :
    ∑ k0 ∈ Finset.Icc 4 kmax, H_odd k0 / (4 * rhoF3 ^ 2) ^ k0 ≤ 1066067 / 1000000 := by
  set r : ℝ := 1 / (4 * rhoF3 ^ 2)
  have hr0 : 0 ≤ r := by dsimp [r]; unfold rhoF3; positivity
  have hr1 : r < 1 := by dsimp [r]; unfold rhoF3; norm_num
  have hterm : ∀ k, H_odd k / (4 * rhoF3 ^ 2) ^ k = H_odd k * r ^ k := by
    intro k; dsimp [r]; rw [one_div_pow, mul_one_div]
  have hnn : ∀ k, 0 ≤ H_odd k * r ^ k := fun k => mul_nonneg (H_odd_nonneg k) (pow_nonneg hr0 k)
  simp only [hterm]
  rw [sum_Icc_split_first _ 4, sum_Icc_split_first _ 5, sum_Icc_split_first _ 6, sum_Icc_split_first _ 7]
  have hif : ∀ (a : ℕ), (if a ≤ kmax then H_odd a * r ^ a else 0) ≤ H_odd a * r ^ a := fun a => by
    split_ifs
    · exact le_rfl
    · exact hnn a
  have hpad : ∑ k0 ∈ Finset.Icc (7 + 1) kmax, H_odd k0 * r ^ k0 ≤
      ∑ k0 ∈ Finset.Icc 8 (max kmax 8), H_odd k0 * r ^ k0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (le_max_left _ _))
    intro k _ _; exact hnn k
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (le_max_right kmax 8)
  rw [hn] at hpad
  have htail : ∑ k0 ∈ Finset.Icc 8 (8 + n), H_odd k0 * r ^ k0 ≤
      r ^ 8 * (H_odd 8 / (1 - r) + (5 / 12 : ℝ) * r / (1 - r) ^ 2) := by
    have hbij : ∑ k0 ∈ Finset.Icc 8 (8 + n), H_odd k0 * r ^ k0 =
        ∑ j ∈ Finset.range (n + 1), H_odd (8 + j) * r ^ (8 + j) := by
      refine Finset.sum_bij (fun k _ => k - 8) ?_ ?_ ?_ ?_
      · intro k hk; dsimp only; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨8 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro k hk; dsimp only; rw [Finset.mem_Icc] at hk
        rw [show 8 + (k - 8) = k by omega]
    rw [hbij]
    have hle : ∑ j ∈ Finset.range (n + 1), H_odd (8 + j) * r ^ (8 + j) ≤
        r ^ 8 * ∑ j ∈ Finset.range (n + 1), (H_odd 8 + (5 / 12 : ℝ) * (j : ℝ)) * r ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      have hH := H_odd_ge8b (8 + j) (by omega)
      rw [show 8 + j - 8 = j by omega] at hH
      have hpow : r ^ (8 + j) = r ^ 8 * r ^ j := pow_add r 8 j
      rw [hpow, show r ^ 8 * ((H_odd 8 + (5 / 12 : ℝ) * (j : ℝ)) * r ^ j) =
          (H_odd 8 + (5 / 12 : ℝ) * (j : ℝ)) * (r ^ 8 * r ^ j) by ring]
      exact mul_le_mul_of_nonneg_right hH (mul_nonneg (pow_nonneg hr0 8) (pow_nonneg hr0 j))
    exact hle.trans (mul_le_mul_of_nonneg_left
      (sum_lin_geom_le (H_odd_nonneg 8) (by norm_num) hr0 hr1 (n + 1)) (pow_nonneg hr0 8))
  have h4 := hif 4; have h5 := hif 5; have h6 := hif 6; have h7 := hif 7
  have hH4 : H_odd 4 = 91072 / 45045 := by unfold H_odd; norm_num [Finset.sum_range_succ]
  have hH5 : H_odd 5 = (10686452707072 / 4512611027925 : ℝ) := by unfold H_odd; norm_num [Finset.sum_range_succ]
  have hH6 : H_odd 6 = (50147388794069321227488256 / 18472920064106597929865025 : ℝ) := by unfold H_odd; norm_num [Finset.sum_range_succ]
  have hH7 : H_odd 7 = (13885373660242348542280932311444486544456371164196864 / 4535922585257272954960512637377797738634127951103625 : ℝ) := by unfold H_odd; norm_num [Finset.sum_range_succ]
  have hH8 : H_odd 8 = (221964270143789404894258539990999112921713853353624423017158743530886996544262882478271521119467812704370688 / 65134729714436885436168002936626505274493455112928327538888490982573786624726691153873697518277375333357875 : ℝ) := by unfold H_odd; norm_num [Finset.sum_range_succ]
  rw [hH8] at htail
  have hnum : (91072 / 45045 : ℝ) * r ^ 4 + (10686452707072 / 4512611027925 : ℝ) * r ^ 5 + (50147388794069321227488256 / 18472920064106597929865025 : ℝ) * r ^ 6 + (13885373660242348542280932311444486544456371164196864 / 4535922585257272954960512637377797738634127951103625 : ℝ) * r ^ 7 +
      r ^ 8 * (((221964270143789404894258539990999112921713853353624423017158743530886996544262882478271521119467812704370688 / 65134729714436885436168002936626505274493455112928327538888490982573786624726691153873697518277375333357875 : ℝ) : ℝ) / (1 - r) + (5 / 12 : ℝ) * r / (1 - r) ^ 2) ≤ 1066067 / 1000000 := by
    dsimp [r]; unfold rhoF3; norm_num
  have e4 : H_odd 4 * r ^ 4 = (91072 / 45045 : ℝ) * r ^ 4 := by rw [hH4]
  have e5 : H_odd 5 * r ^ 5 = (10686452707072 / 4512611027925 : ℝ) * r ^ 5 := by rw [hH5]
  have e6 : H_odd 6 * r ^ 6 = (50147388794069321227488256 / 18472920064106597929865025 : ℝ) * r ^ 6 := by rw [hH6]
  have e7 : H_odd 7 * r ^ 7 = (13885373660242348542280932311444486544456371164196864 / 4535922585257272954960512637377797738634127951103625 : ℝ) * r ^ 7 := by rw [hH7]
  linarith


theorem sum_H_odd_drop_le (kmax : Nat) :
    ∑ k0 ∈ Finset.Icc 2 kmax, H_odd k0 / (4 * rhoF3 ^ 2) ^ k0 ≤ 2037 / 1000 := by
  set r : ℝ := 1 / (4 * rhoF3 ^ 2)
  have hr0 : 0 ≤ r := by dsimp [r]; unfold rhoF3; positivity
  have hr1 : r < 1 := by dsimp [r]; unfold rhoF3; norm_num
  have hH2 : H_odd 2 = 4 / 3 := by unfold H_odd; norm_num [Finset.sum_range_succ]
  have hH3 : H_odd 3 = 176 / 105 := by unfold H_odd; norm_num [Finset.sum_range_succ]
  have hH4 : H_odd 4 = 91072 / 45045 := by unfold H_odd; norm_num [Finset.sum_range_succ]
  have hpad : ∑ k0 ∈ Finset.Icc 2 kmax, H_odd k0 / (4 * rhoF3 ^ 2) ^ k0 ≤
      ∑ k0 ∈ Finset.Icc 2 (max kmax 4), H_odd k0 / (4 * rhoF3 ^ 2) ^ k0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (le_max_left _ _))
    intro k _ _; exact div_nonneg (H_odd_nonneg k) (by unfold rhoF3; positivity)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (le_max_right kmax 4)
  rw [hn] at hpad
  have hsplit : Finset.Icc 2 (4 + n) = insert 2 (insert 3 (Finset.Icc 4 (4 + n))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hpad
  have htail : ∑ k0 ∈ Finset.Icc 4 (4 + n), H_odd k0 / (4 * rhoF3 ^ 2) ^ k0 ≤
      r ^ 4 * (H_odd 4 / (1 - r) + (5 / 12 : ℝ) * r / (1 - r) ^ 2) := by
    have hbij : ∑ k0 ∈ Finset.Icc 4 (4 + n), H_odd k0 / (4 * rhoF3 ^ 2) ^ k0 =
        ∑ j ∈ Finset.range (n + 1), H_odd (4 + j) * r ^ (4 + j) := by
      refine Finset.sum_bij (fun k _ => k - 4) ?_ ?_ ?_ ?_
      · intro k hk; dsimp only; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨4 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro k hk; dsimp only; rw [Finset.mem_Icc] at hk
        rw [show 4 + (k - 4) = k by omega]; dsimp [r]; rw [one_div_pow, mul_one_div]
    rw [hbij]
    have hle : ∑ j ∈ Finset.range (n + 1), H_odd (4 + j) * r ^ (4 + j) ≤
        r ^ 4 * ∑ j ∈ Finset.range (n + 1), (H_odd 4 + (5 / 12 : ℝ) * (j : ℝ)) * r ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      have hH := H_odd_ge4 (4 + j) (by omega)
      rw [show 4 + j - 4 = j by omega] at hH
      have hpow : r ^ (4 + j) = r ^ 4 * r ^ j := pow_add r 4 j
      rw [hpow, show r ^ 4 * ((H_odd 4 + (5 / 12 : ℝ) * (j : ℝ)) * r ^ j) =
          (H_odd 4 + (5 / 12 : ℝ) * (j : ℝ)) * (r ^ 4 * r ^ j) by ring]
      exact mul_le_mul_of_nonneg_right hH (mul_nonneg (pow_nonneg hr0 4) (pow_nonneg hr0 j))
    exact hle.trans (mul_le_mul_of_nonneg_left
      (sum_lin_geom_le (H_odd_nonneg 4) (by norm_num) hr0 hr1 (n + 1)) (pow_nonneg hr0 4))
  have h2_eq : H_odd 2 / (4 * rhoF3 ^ 2) ^ 2 = (4 / 3 : ℝ) * r ^ 2 := by
    rw [hH2]; dsimp [r]; rw [one_div_pow, mul_one_div]
  have h3_eq : H_odd 3 / (4 * rhoF3 ^ 2) ^ 3 = (176 / 105 : ℝ) * r ^ 3 := by
    rw [hH3]; dsimp [r]; rw [one_div_pow, mul_one_div]
  have hnum : (4 / 3 : ℝ) * r ^ 2 + (176 / 105 : ℝ) * r ^ 3 +
      r ^ 4 * ((91072 / 45045 : ℝ) / (1 - r) + (5 / 12 : ℝ) * r / (1 - r) ^ 2) ≤ 2037 / 1000 := by
    dsimp [r]; unfold rhoF3; norm_num
  rw [h2_eq, h3_eq] at hpad
  rw [hH4] at htail
  linarith

theorem evalBadDropStepT_sound (i d t g : Nat) (hi2 : 2 ≤ i) (hi_lt : i < 4096) (hd : d ≤ 255)
    (hg : 2 * min d (i / 2) + g ≤ i) (hg2 : g + 2 ≤ i) :
    ((BadDropE i d g).card : ℝ) ≤ (evalBadDropStepT i d t g).toReal * (2 : ℝ) ^ 256 := by
  have hb := badDrop_step_bound_w11 i d t g hi2 hd hg hg2 (fun _ => true)
  simp only [↓reduceIte] at hb
  have hrF3 : rhoF3 ≤ d_rhoF3.toReal := by unfold rhoF3 d_rhoF3 DyadicHi.toReal; norm_num
  have hrF3_nn : 0 ≤ rhoF3 := by unfold rhoF3; norm_num
  have hrF3_ne : rhoF3 ≠ 0 := by unfold rhoF3; norm_num
  have hpos_le : (∑ k0 ∈ Finset.Icc 4 (min d (i / 2)),
      (4 * (1 + 1 / (2 : ℝ) ^ t)) * H_odd k0 * (2 : ℝ) ^ d / (4 : ℝ) ^ k0 * phiF3 1 1 * rhoF3 ^ (i - 2 * k0 - g) / (2 : ℝ) ^ g) ≤
      (4 * (1 + 1 / (2 : ℝ) ^ t)) * (1066067 / 1000000 : ℝ) * (2 : ℝ) ^ d * phiF3 1 1 * rhoF3 ^ (i - g) / (2 : ℝ) ^ g := by
    have hfactor : ∀ k0 ∈ Finset.Icc 4 (min d (i / 2)),
        (4 * (1 + 1 / (2 : ℝ) ^ t)) * H_odd k0 * (2 : ℝ) ^ d / (4 : ℝ) ^ k0 * phiF3 1 1 * rhoF3 ^ (i - 2 * k0 - g) / (2 : ℝ) ^ g =
        ((4 * (1 + 1 / (2 : ℝ) ^ t)) * (2 : ℝ) ^ d * phiF3 1 1 * rhoF3 ^ (i - g) / (2 : ℝ) ^ g) *
          (H_odd k0 / (4 * rhoF3 ^ 2) ^ k0) := by
      intro k0 hk0
      have h2k : 2 * k0 + g ≤ i := by have := (Finset.mem_Icc.mp hk0).2; omega
      have hpow_i : rhoF3 ^ (i - g) = rhoF3 ^ (i - 2 * k0 - g) * (rhoF3 ^ 2) ^ k0 := by
        rw [← pow_mul, ← pow_add, show i - 2 * k0 - g + 2 * k0 = i - g by omega]
      have hmul_pow : (4 * rhoF3 ^ 2) ^ k0 = (4 : ℝ) ^ k0 * (rhoF3 ^ 2) ^ k0 := mul_pow 4 (rhoF3 ^ 2) k0
      have hne4 : (4 : ℝ) ^ k0 ≠ 0 := by positivity
      have hner : (rhoF3 ^ 2) ^ k0 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hrF3_ne)
      rw [hpow_i, hmul_pow]
      field_simp [hne4, hner]
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    have hnn : 0 ≤ (4 * (1 + 1 / (2 : ℝ) ^ t)) * (2 : ℝ) ^ d * phiF3 1 1 * rhoF3 ^ (i - g) / (2 : ℝ) ^ g := by
      have hf := (phiF3_pos (C := 1) (D := 1) (by norm_num) (by norm_num)).le
      positivity
    exact (mul_le_mul_of_nonneg_left (sum_H_odd_drop_tail4_le (min d (i / 2))) hnn).trans_eq (by ring)
  have hρpos : (0 : ℝ) < rhoF3 := by unfold rhoF3; norm_num
  have hopt2 : (if 2 ≤ min d (i / 2) then (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * (1536573 / 1000000 : ℝ) * rhoF3 ^ (i - 4 - g) / (2 : ℝ) ^ g else 0) ≤
      (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * ((1536573 / 1000000 : ℝ) / rhoF3 ^ 2) * rhoF3 ^ (i - 2 - g) / (2 : ℝ) ^ g := by
    split_ifs with hk
    · have hp : rhoF3 ^ (i - 2 - g) = rhoF3 ^ (i - 4 - g) * rhoF3 ^ 2 := by
        rw [← pow_add, show i - 4 - g + 2 = i - 2 - g by omega]
      rw [hp]; apply le_of_eq; field_simp
    · positivity
  have hopt3 : (if 3 ≤ min d (i / 2) then (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * (672653 / 1000000 : ℝ) * rhoF3 ^ (i - 6 - g) / (2 : ℝ) ^ g else 0) ≤
      (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * ((672653 / 1000000 : ℝ) / rhoF3 ^ 4) * rhoF3 ^ (i - 2 - g) / (2 : ℝ) ^ g := by
    split_ifs with hk
    · have hp : rhoF3 ^ (i - 2 - g) = rhoF3 ^ (i - 6 - g) * rhoF3 ^ 4 := by
        rw [← pow_add, show i - 6 - g + 4 = i - 2 - g by omega]
      rw [hp]; apply le_of_eq; field_simp
    · positivity
  have hd1_comb :
      (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * phiF3 2 1 * rhoF3 ^ (i - 1 - g) / (2 : ℝ) ^ g +
      (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * phiF3 2 1 * rhoF3 ^ (i - 2 - g) / (2 : ℝ) ^ g +
      (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * ((1536573 / 1000000 : ℝ) / rhoF3 ^ 2) * rhoF3 ^ (i - 2 - g) / (2 : ℝ) ^ g +
      (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * ((672653 / 1000000 : ℝ) / rhoF3 ^ 4) * rhoF3 ^ (i - 2 - g) / (2 : ℝ) ^ g +
      (4 * (1 + 1 / (2 : ℝ) ^ t)) * (1066067 / 1000000 : ℝ) * (2 : ℝ) ^ d * phiF3 1 1 * rhoF3 ^ (i - g) / (2 : ℝ) ^ g ≤
      (((d_dropBase.mul ⟨2 ^ t + 1, -(t : Int)⟩).mul (d_rhoF3.pow (i - 2 - g))).shift ((d : Int) - (g : Int))).toReal := by
    have hr1 : rhoF3 ^ (i - 1 - g) = rhoF3 * rhoF3 ^ (i - 2 - g) := by
      rw [← pow_succ', show i - 2 - g + 1 = i - 1 - g by omega]
    have hr2 : rhoF3 ^ (i - g) = rhoF3 ^ 2 * rhoF3 ^ (i - 2 - g) := by
      rw [← pow_add, show 2 + (i - 2 - g) = i - g by omega]
    have hbase : phiF3 2 1 * (1 + rhoF3) + (1536573 / 1000000 : ℝ) / rhoF3 ^ 2 + (672653 / 1000000 : ℝ) / rhoF3 ^ 4 +
        4 * (1066067 / 1000000 : ℝ) * phiF3 1 1 * rhoF3 ^ 2 ≤ d_dropBase.toReal := by
      have hf1 := phiF3_11_le
      have hf2 := phiF3_21_le
      unfold d_dropBase DyadicHi.toReal rhoF3; norm_num at *; linarith
    have hX : (1 + 1 / (2 : ℝ) ^ t) = (⟨2 ^ t + 1, -(t : Int)⟩ : DyadicHi).toReal := by
      unfold DyadicHi.toReal; push_cast; rw [zpow_neg, zpow_natCast]; field_simp
    have hXnn : (0 : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ t) := by positivity
    have hc_le : (1 + 1 / (2 : ℝ) ^ t) * phiF3 2 1 * (1 + rhoF3) + (1 + 1 / (2 : ℝ) ^ t) * ((1536573 / 1000000 : ℝ) / rhoF3 ^ 2) +
        (1 + 1 / (2 : ℝ) ^ t) * ((672653 / 1000000 : ℝ) / rhoF3 ^ 4) +
        (4 * (1 + 1 / (2 : ℝ) ^ t)) * (1066067 / 1000000 : ℝ) * phiF3 1 1 * rhoF3 ^ 2 ≤
        (d_dropBase.mul ⟨2 ^ t + 1, -(t : Int)⟩).toReal := by
      calc (1 + 1 / (2 : ℝ) ^ t) * phiF3 2 1 * (1 + rhoF3) + (1 + 1 / (2 : ℝ) ^ t) * ((1536573 / 1000000 : ℝ) / rhoF3 ^ 2) +
            (1 + 1 / (2 : ℝ) ^ t) * ((672653 / 1000000 : ℝ) / rhoF3 ^ 4) +
            (4 * (1 + 1 / (2 : ℝ) ^ t)) * (1066067 / 1000000 : ℝ) * phiF3 1 1 * rhoF3 ^ 2
          = (phiF3 2 1 * (1 + rhoF3) + (1536573 / 1000000 : ℝ) / rhoF3 ^ 2 + (672653 / 1000000 : ℝ) / rhoF3 ^ 4 +
              4 * (1066067 / 1000000 : ℝ) * phiF3 1 1 * rhoF3 ^ 2) * (1 + 1 / (2 : ℝ) ^ t) := by ring
        _ ≤ d_dropBase.toReal * (1 + 1 / (2 : ℝ) ^ t) := mul_le_mul_of_nonneg_right hbase hXnn
        _ = d_dropBase.toReal * (⟨2 ^ t + 1, -(t : Int)⟩ : DyadicHi).toReal := by rw [← hX]
        _ ≤ _ := DyadicHi.mul_sound _ _
    have hp := (pow_le_pow_left₀ hrF3_nn hrF3 (i - 2 - g)).trans (DyadicHi.pow_sound _ (i - 2 - g) (by omega))
    have hmul := (mul_le_mul hc_le hp (pow_nonneg hrF3_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * phiF3 2 1 * rhoF3 ^ (i - 1 - g) / (2 : ℝ) ^ g +
        (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * phiF3 2 1 * rhoF3 ^ (i - 2 - g) / (2 : ℝ) ^ g +
        (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * ((1536573 / 1000000 : ℝ) / rhoF3 ^ 2) * rhoF3 ^ (i - 2 - g) / (2 : ℝ) ^ g +
        (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * ((672653 / 1000000 : ℝ) / rhoF3 ^ 4) * rhoF3 ^ (i - 2 - g) / (2 : ℝ) ^ g +
        (4 * (1 + 1 / (2 : ℝ) ^ t)) * (1066067 / 1000000 : ℝ) * (2 : ℝ) ^ d * phiF3 1 1 * rhoF3 ^ (i - g) / (2 : ℝ) ^ g =
        (((1 + 1 / (2 : ℝ) ^ t) * phiF3 2 1 * (1 + rhoF3) + (1 + 1 / (2 : ℝ) ^ t) * ((1536573 / 1000000 : ℝ) / rhoF3 ^ 2) +
          (1 + 1 / (2 : ℝ) ^ t) * ((672653 / 1000000 : ℝ) / rhoF3 ^ 4) +
          (4 * (1 + 1 / (2 : ℝ) ^ t)) * (1066067 / 1000000 : ℝ) * phiF3 1 1 * rhoF3 ^ 2) *
          rhoF3 ^ (i - 2 - g)) * (2 : ℝ) ^ ((d : Int) - (g : Int)) := by
      rw [hr1, hr2, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; ring
    rw [hrew]; exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans (DyadicHi.shift_sound _ _)
  have htail : (if d < i / 2 then 1 / (2 : ℝ) ^ (i - d) else 1 / (2 : ℝ) ^ (i / 2 + 1)) ≤
      (DyadicHi.one.shift (-(if d < i / 2 then ((i - d : Nat) : Int) else ((i / 2 + 1 : Nat) : Int)))).toReal := by
    have := DyadicHi.shift_sound DyadicHi.one (-(if d < i / 2 then ((i - d : Nat) : Int) else ((i / 2 + 1 : Nat) : Int)))
    simp only [DyadicHi.toReal_one, one_mul, zpow_neg] at this
    split_ifs at this ⊢ <;> simpa only [zpow_natCast, one_div] using this
  have hd2 : (if i + d + t ≤ 255 then (0 : ℝ) else (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ 256 * (((565153 : ℝ) + 79065 * ((i - g : Nat) : ℝ)) / (176400 * (4 : ℝ) ^ g) + ((799556 : ℝ) + 158130 * ((i - g : Nat) : ℝ)) / 176400))) ≤
      (if i + d + t ≤ 255 then DyadicHi.zero else
        (DyadicHi.ofRat ((565153 + 79065 * (i - g)) + (799556 + 158130 * (i - g)) * 4 ^ g) (176400 * 4 ^ g)).shift ((2 * d : Int) - 256 + (t : Int))).toReal := by
    split_ifs
    · rw [DyadicHi.toReal_zero]
    · have hn := DyadicHi.ofRat_sound ((565153 + 79065 * (i - g)) + (799556 + 158130 * (i - g)) * 4 ^ g) (176400 * 4 ^ g) (by positivity)
      have hrew : (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ 256 * (((565153 : ℝ) + 79065 * ((i - g : Nat) : ℝ)) / (176400 * (4 : ℝ) ^ g) + ((799556 : ℝ) + 158130 * ((i - g : Nat) : ℝ)) / 176400)) =
          ((((565153 + 79065 * (i - g)) + (799556 + 158130 * (i - g)) * 4 ^ g : Nat) : ℝ) / ((176400 * 4 ^ g : Nat) : ℝ)) *
            (2 : ℝ) ^ ((2 * d : Int) - 256 + (t : Int)) := by
        have he : ((2 * d : Int) - 256 + (t : Int)) = ((2 * d + t : Nat) : Int) - ((256 : Nat) : Int) := by push_cast; omega
        rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
        push_cast; field_simp; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hd1_le :
      (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * phiF3 2 1 * rhoF3 ^ (i - 1 - g) / (2 : ℝ) ^ g +
      (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * phiF3 2 1 * rhoF3 ^ (i - 2 - g) / (2 : ℝ) ^ g +
      (if 2 ≤ min d (i / 2) then (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * (1536573 / 1000000 : ℝ) * rhoF3 ^ (i - 4 - g) / (2 : ℝ) ^ g else 0) +
      (if 3 ≤ min d (i / 2) then (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ d * (672653 / 1000000 : ℝ) * rhoF3 ^ (i - 6 - g) / (2 : ℝ) ^ g else 0) +
      (∑ k0 ∈ Finset.Icc 4 (min d (i / 2)),
        (4 * (1 + 1 / (2 : ℝ) ^ t)) * H_odd k0 * (2 : ℝ) ^ d / (4 : ℝ) ^ k0 * phiF3 1 1 * rhoF3 ^ (i - 2 * k0 - g) / (2 : ℝ) ^ g) ≤
      (((d_dropBase.mul ⟨2 ^ t + 1, -(t : Int)⟩).mul (d_rhoF3.pow (i - 2 - g))).shift ((d : Int) - (g : Int))).toReal := by
    linarith
  have hsum : _ ≤ (evalBadDropStepT i d t g).toReal :=
    (add_le_add ((add_le_add hd1_le htail).trans (DyadicHi.add_sound _ _)) hd2).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

theorem evalBadDropStep_sound (S : Nat) (pw : Nat → Nat) (i d : Nat) (hi2 : 2 ≤ i) (hi_lt : i < 4096)
    (hd : d ≤ 255) :
    ((BadDropE i d (dropGap S pw i d)).card : ℝ) ≤ (evalBadDropStep S pw i d).toReal * (2 : ℝ) ^ 256 := by
  have hspec := dropGap_spec S pw i d
  have hg : 2 * min d (i / 2) + dropGap S pw i d ≤ i ∧ dropGap S pw i d + 2 ≤ i := by
    rcases hspec with h0 | h
    · rw [h0]; omega
    · exact ⟨h.2.2.2.1, h.2.1⟩
  exact evalBadDropStepT_sound i d (dropTg i d (dropGap S pw i d)) (dropGap S pw i d) hi2 hi_lt hd hg.1 hg.2

/-! ### 11. Concrete Wave 11 plans and certified `BadStack` theorems (`env460`, `env465`, `env485`, `env500`, `env510`) -/

def plan460 : List BadSEntry := [
  .k0 4 4 228 508,
  .k1Red 4 4 227 508,
  .opt1 4 4 226 506 true,
  .opt1 4 4 225 504 true,
  .opt1 4 4 223 504 true,
  .opt2 4 4 219 509,
  .opt2 4 4 217 509,
  .opt2 4 4 214 511,
  .opt2 4 4 212 510,
  .opt2 4 4 210 510,
  .opt2 4 4 208 510,
  .opt2 4 4 206 510,
  .opt2 4 4 204 510,
  .opt2 4 4 202 510,
  .opt2 4 4 200 509,
  .opt2 4 4 197 511,
  .opt2 4 4 195 511,
  .opt2 4 4 193 511,
  .opt2 4 4 191 510,
  .opt2 4 4 189 510,
  .opt2 4 4 187 510,
  .opt2 4 4 185 510,
  .opt2 4 4 183 510,
  .opt2 4 4 180 511,
  .opt2 4 4 178 511,
  .opt2 4 4 176 511,
  .opt2 4 4 174 511,
  .opt2 4 4 172 510,
  .opt2 4 4 170 510,
  .opt2 4 4 168 510,
  .opt2 4 4 166 510,
  .opt2 4 4 163 511,
  .opt2 4 4 161 511
]


def plan485 : List BadSEntry := [
  .k0 7 5 243 633,
  .k1Red 7 5 242 634,
  .opt1 7 5 241 632 true,
  .opt1 7 5 240 629 true,
  .opt1 7 5 239 627 true,
  .opt2 7 5 234 635,
  .opt2 7 5 232 635,
  .opt2 7 5 230 635,
  .opt2 5 5 227 637,
  .opt2 5 5 225 637,
  .opt2 5 5 223 637,
  .opt2 5 5 221 637,
  .opt2 5 5 219 637,
  .opt2 5 5 217 637,
  .opt2 5 5 215 636,
  .opt2 5 5 213 636,
  .opt2 5 5 211 636,
  .opt2 5 5 209 636,
  .opt2 5 5 207 636,
  .opt2 5 5 205 636,
  .opt2 5 5 202 638,
  .opt2 5 5 200 638,
  .opt2 5 5 198 638,
  .opt2 5 5 196 637,
  .opt2 5 5 194 637,
  .opt2 5 5 192 637,
  .opt2 5 5 190 637,
  .opt2 5 5 188 637,
  .opt2 5 5 186 637,
  .opt2 5 5 184 636,
  .opt2 5 5 182 636,
  .opt2 5 5 180 636,
  .opt2 5 5 178 636,
  .opt2 5 5 176 636,
  .opt2 5 5 173 638,
  .opt2 5 4 171 511,
  .opt2 5 4 169 511,
  .opt2 5 4 167 510,
  .opt2 4 4 165 510,
  .opt2 4 4 163 510,
  .opt2 4 4 161 510,
  .opt2 4 4 159 510,
  .opt2 4 4 156 511,
  .opt2 4 4 154 511,
  .opt2 4 4 152 511,
  .opt2 4 4 150 510,
  .opt2 4 4 148 510,
  .opt2 4 4 146 510,
  .opt2 4 4 144 510,
  .opt2 4 4 142 510,
  .opt2 4 4 139 511,
  .opt2 4 4 137 511,
  .opt2 4 4 135 511,
  .opt2 4 4 133 510,
  .opt2 4 4 131 510,
  .opt2 4 4 129 510,
  .opt2 4 4 127 510,
  .opt2 4 4 124 511,
  .opt2 4 4 122 511,
  .opt2 4 4 120 511,
  .opt2 4 4 118 511
]

def plan500 : List BadSEntry := [
  .k0 9 7 248 886,
  .k1Red 7 7 247 887,
  .opt1 7 7 246 884 true,
  .opt1 7 7 245 881 true,
  .opt1 7 7 244 877 true,
  .opt2 7 7 239 889,
  .opt2 7 7 237 889,
  .opt2 7 7 235 889,
  .opt2 7 7 233 889,
  .opt2 7 7 231 889,
  .opt2 7 7 229 889,
  .opt2 7 7 227 889,
  .opt2 7 7 225 889,
  .opt2 7 7 223 888,
  .opt2 7 7 221 888,
  .opt2 7 7 219 888,
  .opt2 7 7 217 888,
  .opt2 7 7 215 888,
  .opt2 7 7 212 891,
  .opt2 7 7 210 891,
  .opt2 7 7 208 891,
  .opt2 7 7 206 891,
  .opt2 7 7 204 891,
  .opt2 7 7 202 891,
  .opt2 7 7 200 891,
  .opt2 7 7 198 891,
  .opt2 7 7 196 891,
  .opt2 7 7 194 890,
  .opt2 7 7 192 890,
  .opt2 7 7 190 890,
  .opt2 7 7 188 890,
  .opt2 7 7 186 890,
  .opt2 7 7 184 890,
  .opt2 7 7 182 890,
  .opt2 7 7 180 890,
  .opt2 7 7 178 889,
  .opt2 7 7 176 889,
  .opt2 7 7 174 889,
  .opt2 7 7 172 889,
  .opt2 7 7 170 889,
  .opt2 7 7 168 889,
  .opt2 5 7 165 892,
  .opt2 5 7 163 892,
  .opt2 5 7 161 892,
  .opt2 5 7 159 892,
  .opt2 5 7 157 892,
  .opt2 5 7 155 892,
  .opt2 5 7 153 891,
  .opt2 5 7 151 891,
  .opt2 5 7 149 891,
  .opt2 5 5 146 638,
  .opt2 5 5 144 637,
  .opt2 5 5 142 637,
  .opt2 5 5 140 637,
  .opt2 5 5 138 637,
  .opt2 5 5 136 637,
  .opt2 5 5 134 636,
  .opt2 5 5 132 636,
  .opt2 5 5 130 636,
  .opt2 5 5 128 636,
  .opt2 5 5 126 636,
  .opt2 5 5 123 638,
  .opt2 4 5 121 638,
  .opt2 4 5 119 637,
  .opt2 4 5 117 637,
  .opt2 4 5 115 637,
  .opt2 4 5 113 637,
  .opt2 4 5 110 639,
  .opt2 4 5 108 639,
  .opt2 4 5 106 639,
  .opt2 4 5 104 639,
  .opt2 4 5 102 638,
  .opt2 4 5 100 638,
  .opt2 4 5 98 638,
  .opt2 4 5 95 640,
  .opt2 4 5 93 640
]

def plan510 : List BadSEntry := [
  .k0 9 7 255 891,
  .k1Red 9 7 254 893,
  .opt1 9 7 253 890 true,
  .opt1 9 7 252 886 true,
  .opt1 9 7 251 883 true,
  .opt2 9 7 246 894,
  .opt2 9 7 244 894,
  .opt2 9 7 242 894,
  .opt2 9 7 240 894,
  .opt2 9 7 238 894,
  .opt2 9 7 236 894,
  .opt2 9 7 234 894,
  .opt2 9 7 232 894,
  .opt2 9 7 230 894,
  .opt2 9 7 228 894,
  .opt2 9 7 226 894,
  .opt2 9 7 224 894,
  .opt2 9 7 222 894,
  .opt2 9 7 220 894,
  .opt2 9 7 218 893,
  .opt2 9 7 216 893,
  .opt2 9 7 214 893,
  .opt2 9 7 212 893,
  .opt2 9 7 210 893,
  .opt2 9 7 208 893,
  .opt2 9 7 206 893,
  .opt2 9 7 204 893,
  .opt2 9 7 202 893,
  .opt2 9 7 200 892,
  .opt2 9 7 198 892,
  .opt2 9 7 196 892,
  .opt2 9 7 194 892,
  .opt2 9 7 192 892,
  .opt2 9 7 190 892,
  .opt2 9 7 188 892,
  .opt2 9 7 186 892,
  .opt2 9 7 183 895,
  .opt2 9 7 181 895,
  .opt2 9 7 179 895,
  .opt2 9 7 178 891,
  .opt2 9 7 175 894,
  .opt2 9 7 173 894,
  .opt2 9 7 171 894,
  .opt2 9 7 169 894,
  .opt2 9 7 167 894,
  .opt2 9 7 165 894,
  .opt2 9 7 163 894,
  .opt2 9 7 161 894,
  .opt2 9 7 159 893,
  .opt2 9 7 157 893,
  .opt2 9 7 155 893,
  .opt2 9 7 153 893,
  .opt2 9 7 151 893,
  .opt2 9 7 149 893,
  .opt2 9 7 147 893,
  .opt2 9 7 145 893,
  .opt2 9 7 143 892,
  .opt2 9 7 141 892,
  .opt2 9 7 139 892,
  .opt2 9 7 137 892,
  .opt2 9 7 135 892,
  .opt2 9 7 133 892,
  .opt2 9 7 131 892,
  .opt2 9 7 129 892,
  .opt2 9 7 127 891,
  .opt2 9 7 125 891,
  .opt2 9 7 123 891,
  .opt2 9 7 121 891,
  .opt2 9 7 119 891,
  .opt2 9 7 117 891,
  .opt2 9 7 115 891,
  .opt2 9 7 113 891,
  .opt2 9 7 111 890,
  .opt2 9 7 109 890,
  .opt2 9 7 107 890,
  .opt2 9 7 105 890,
  .opt2 9 7 103 890,
  .opt2 9 7 101 890,
  .opt2 9 7 99 890,
  .opt2 9 7 97 890,
  .opt2 9 7 95 889,
  .opt2 9 7 93 889,
  .opt2 9 7 91 889,
  .opt2 9 7 89 889,
  .opt2 9 7 87 889,
  .opt2 9 7 85 889,
  .opt2 9 7 83 889,
  .opt2 7 7 80 892,
  .opt2 7 7 78 892,
  .opt2 7 7 76 892,
  .opt2 7 7 74 891,
  .opt2 7 7 72 891,
  .opt2 7 7 70 891,
  .opt2 7 7 68 891,
  .opt2 7 7 66 891,
  .opt2 7 7 64 891,
  .opt2 7 7 62 891,
  .opt2 7 7 60 891,
  .opt2 7 7 58 890,
  .opt2 7 7 56 890
]



theorem cert460_drops : ∀ i < 460, 1 ≤ i → LocalKernel.env460PostW i < (if i = 0 then 258 else LocalKernel.env460PostW (i - 1)) → LocalKernel.env460PostW i < 460 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env460PostW i ∧ LocalKernel.env460PostW i ≤ 257 := by
  decide +kernel

theorem cert460_valid : validPlanAux 460 0 plan460 = true := by decide +kernel

theorem cert460_le : (evalEnvTotal 460 LocalKernel.env460PostW plan460).leRat 1431 (10 ^ 10) = true := by
  decide +kernel

theorem cert485_drops : ∀ i < 485, 1 ≤ i → LocalKernel.env485PostW i < (if i = 0 then 258 else LocalKernel.env485PostW (i - 1)) → LocalKernel.env485PostW i < 485 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env485PostW i ∧ LocalKernel.env485PostW i ≤ 257 := by
  decide +kernel

theorem cert485_valid : validPlanAux 485 0 plan485 = true := by decide +kernel

theorem cert485_le : (evalEnvTotal 485 LocalKernel.env485PostW plan485).leRat 453 (10 ^ 16) = true := by
  decide +kernel

theorem cert500_drops : ∀ i < 495, 1 ≤ i → LocalKernel.env500PostW i < (if i = 0 then 258 else LocalKernel.env500PostW (i - 1)) → LocalKernel.env500PostW i < 495 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env500PostW i ∧ LocalKernel.env500PostW i ≤ 257 := by
  decide +kernel

theorem cert500_valid : validPlanAux 495 0 plan500 = true := by decide +kernel

theorem cert500_le : (evalEnvTotal 495 LocalKernel.env500PostW plan500).leRat 13767 (10 ^ 22) = true := by
  decide +kernel

theorem cert510_drops : ∀ i < 510, 1 ≤ i → LocalKernel.env510PostW i < (if i = 0 then 258 else LocalKernel.env510PostW (i - 1)) → LocalKernel.env510PostW i < 510 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env510PostW i ∧ LocalKernel.env510PostW i ≤ 257 := by
  decide +kernel

theorem cert510_valid : validPlanAux 510 0 plan510 = true := by decide +kernel

theorem cert510_le : (evalEnvTotal 510 LocalKernel.env510PostW plan510).leRat 151 (10 ^ 27) = true := by
  decide +kernel

end
end ShorECDLP.Entrant.SkywalkTail485
