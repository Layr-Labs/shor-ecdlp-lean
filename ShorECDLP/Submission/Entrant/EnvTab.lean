set_option maxRecDepth 100000

/-! Free-form `postW` envelope tables for the Skywalk tail kernels (DP-optimised), split out so they
elaborate in parallel with the `ECDSAAdd`/`StackBase` chain. -/

namespace ShorECDLP.Entrant.LocalKernel

/-- Free-form DP envelope (balanced `if` tree, `O(log S)` lookups). -/
def env460PostW (i : Nat) : Nat :=
  if 460 ≤ i then 2 else
  (if i < 226 then (if i < 113 then (if i < 55 then 258
        else (if i < 84 then (if i < 69 then (if i < 61 then (if i < 58 then (if i < 57 then 257
                  else 256)
                else (if i < 60 then 255
                  else 254))
              else (if i < 64 then (if i < 63 then 253
                  else 252)
                else (if i < 66 then 251
                  else (if i < 67 then 250
                    else 249))))
            else (if i < 76 then (if i < 72 then (if i < 70 then 248
                  else 247)
                else (if i < 73 then 246
                  else (if i < 75 then 245
                    else 244)))
              else (if i < 80 then (if i < 78 then 243
                  else 242)
                else (if i < 81 then 241
                  else (if i < 83 then 240
                    else 239)))))
          else (if i < 98 then (if i < 90 then (if i < 87 then (if i < 86 then 238
                  else 237)
                else (if i < 89 then 236
                  else 235))
              else (if i < 93 then (if i < 92 then 234
                  else 233)
                else (if i < 95 then 232
                  else (if i < 96 then 231
                    else 230))))
            else (if i < 105 then (if i < 101 then (if i < 99 then 229
                  else 228)
                else (if i < 102 then 227
                  else (if i < 104 then 226
                    else 225)))
              else (if i < 108 then (if i < 107 then 224
                  else 223)
                else (if i < 110 then 222
                  else (if i < 111 then 221
                    else 220)))))))
      else (if i < 169 then (if i < 140 then (if i < 126 then (if i < 119 then (if i < 116 then (if i < 114 then 219
                  else 218)
                else (if i < 117 then 217
                  else 216))
              else (if i < 122 then (if i < 120 then 215
                  else 214)
                else (if i < 123 then 213
                  else (if i < 125 then 212
                    else 211))))
            else (if i < 132 then (if i < 129 then (if i < 128 then 210
                  else 209)
                else (if i < 131 then 208
                  else 207))
              else (if i < 135 then (if i < 134 then 206
                  else 205)
                else (if i < 137 then 204
                  else (if i < 139 then 203
                    else 202)))))
          else (if i < 154 then (if i < 146 then (if i < 143 then (if i < 142 then 201
                  else 200)
                else (if i < 145 then 199
                  else 198))
              else (if i < 149 then (if i < 148 then 197
                  else 196)
                else (if i < 151 then 195
                  else (if i < 152 then 194
                    else 193))))
            else (if i < 161 then (if i < 157 then (if i < 155 then 192
                  else 191)
                else (if i < 158 then 190
                  else (if i < 160 then 189
                    else 188)))
              else (if i < 164 then (if i < 163 then 187
                  else 186)
                else (if i < 166 then 185
                  else (if i < 167 then 184
                    else 183))))))
        else (if i < 197 then (if i < 182 then (if i < 175 then (if i < 172 then (if i < 170 then 182
                  else 181)
                else (if i < 173 then 180
                  else 179))
              else (if i < 178 then (if i < 176 then 178
                  else 177)
                else (if i < 179 then 176
                  else (if i < 181 then 175
                    else 174))))
            else (if i < 188 then (if i < 185 then (if i < 184 then 173
                  else 172)
                else (if i < 187 then 171
                  else 170))
              else (if i < 191 then (if i < 190 then 169
                  else 168)
                else (if i < 194 then (if i < 193 then 167
                    else 166)
                  else (if i < 196 then 165
                    else 164)))))
          else (if i < 211 then (if i < 204 then (if i < 199 then 163
                else (if i < 201 then 162
                  else (if i < 202 then 161
                    else 160)))
              else (if i < 207 then (if i < 205 then 159
                  else 158)
                else (if i < 208 then 157
                  else (if i < 210 then 156
                    else 155))))
            else (if i < 217 then (if i < 214 then (if i < 213 then 154
                  else 153)
                else (if i < 216 then 152
                  else 151))
              else (if i < 221 then (if i < 219 then 150
                  else 149)
                else (if i < 223 then 148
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
/-- Free-form DP envelope (balanced `if` tree, `O(log S)` lookups). -/
def env485PostW (i : Nat) : Nat :=
  if 485 ≤ i then 2 else
  (if i < 241 then (if i < 120 then (if i < 85 then 258
        else (if i < 102 then (if i < 93 then (if i < 88 then (if i < 87 then 257
                else 256)
              else (if i < 90 then 255
                else (if i < 91 then 254
                  else 253)))
            else (if i < 97 then (if i < 94 then 252
                else (if i < 96 then 251
                  else 250))
              else (if i < 99 then 249
                else (if i < 100 then 248
                  else 247))))
          else (if i < 111 then (if i < 106 then (if i < 103 then 246
                else (if i < 105 then 245
                  else 244))
              else (if i < 108 then 243
                else (if i < 110 then 242
                  else 241)))
            else (if i < 114 then (if i < 113 then 240
                else 239)
              else (if i < 117 then (if i < 116 then 238
                  else 237)
                else (if i < 119 then 236
                  else 235))))))
      else (if i < 179 then (if i < 149 then (if i < 134 then (if i < 126 then (if i < 123 then (if i < 122 then 234
                  else 233)
                else (if i < 125 then 232
                  else 231))
              else (if i < 129 then (if i < 128 then 230
                  else 229)
                else (if i < 131 then 228
                  else (if i < 132 then 227
                    else 226))))
            else (if i < 141 then (if i < 137 then (if i < 135 then 225
                  else 224)
                else (if i < 138 then 223
                  else (if i < 140 then 222
                    else 221)))
              else (if i < 144 then (if i < 143 then 220
                  else 219)
                else (if i < 146 then 218
                  else (if i < 147 then 217
                    else 216)))))
          else (if i < 164 then (if i < 156 then (if i < 152 then (if i < 150 then 215
                  else 214)
                else (if i < 153 then 213
                  else (if i < 155 then 212
                    else 211)))
              else (if i < 159 then (if i < 158 then 210
                  else 209)
                else (if i < 161 then 208
                  else (if i < 162 then 207
                    else 206))))
            else (if i < 170 then (if i < 167 then (if i < 165 then 205
                  else 204)
                else (if i < 168 then 203
                  else 202))
              else (if i < 173 then (if i < 172 then 201
                  else 200)
                else (if i < 176 then (if i < 175 then 199
                    else 198)
                  else (if i < 178 then 197
                    else 196))))))
        else (if i < 209 then (if i < 194 then (if i < 185 then (if i < 182 then (if i < 181 then 195
                  else 194)
                else (if i < 184 then 193
                  else 192))
              else (if i < 188 then (if i < 187 then 191
                  else 190)
                else (if i < 191 then (if i < 190 then 189
                    else 188)
                  else (if i < 193 then 187
                    else 186))))
            else (if i < 200 then (if i < 197 then (if i < 196 then 185
                  else 184)
                else (if i < 199 then 183
                  else 182))
              else (if i < 203 then (if i < 202 then 181
                  else 180)
                else (if i < 206 then (if i < 205 then 179
                    else 178)
                  else (if i < 208 then 177
                    else 176)))))
          else (if i < 224 then (if i < 215 then (if i < 212 then (if i < 211 then 175
                  else 174)
                else (if i < 214 then 173
                  else 172))
              else (if i < 218 then (if i < 217 then 171
                  else 170)
                else (if i < 221 then (if i < 220 then 169
                    else 168)
                  else (if i < 223 then 167
                    else 166))))
            else (if i < 232 then (if i < 227 then (if i < 226 then 165
                  else 164)
                else (if i < 229 then 163
                  else (if i < 231 then 162
                    else 161)))
              else (if i < 236 then (if i < 234 then 160
                  else 159)
                else (if i < 238 then 158
                  else 157)))))))
    else (if i < 363 then (if i < 331 then 156
        else (if i < 347 then (if i < 339 then (if i < 335 then (if i < 333 then (if i < 332 then 155
                  else 154)
                else (if i < 334 then 153
                  else 152))
              else (if i < 337 then (if i < 336 then 151
                  else 150)
                else (if i < 338 then 149
                  else 148)))
            else (if i < 343 then (if i < 341 then (if i < 340 then 147
                  else 146)
                else (if i < 342 then 145
                  else 144))
              else (if i < 345 then (if i < 344 then 143
                  else 142)
                else (if i < 346 then 141
                  else 140))))
          else (if i < 355 then (if i < 351 then (if i < 349 then (if i < 348 then 139
                  else 138)
                else (if i < 350 then 137
                  else 136))
              else (if i < 353 then (if i < 352 then 135
                  else 134)
                else (if i < 354 then 133
                  else 132)))
            else (if i < 359 then (if i < 357 then (if i < 356 then 131
                  else 130)
                else (if i < 358 then 129
                  else 128))
              else (if i < 361 then (if i < 360 then 127
                  else 126)
                else (if i < 362 then 125
                  else 124))))))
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
/-- Free-form DP envelope (balanced `if` tree, `O(log S)` lookups). -/
def env500PostW (i : Nat) : Nat :=
  if 495 ≤ i then 2 else
  (if i < 247 then (if i < 122 then (if i < 111 then 258
        else (if i < 116 then (if i < 113 then 257
            else (if i < 115 then 256
              else 255))
          else (if i < 119 then (if i < 118 then 254
              else 253)
            else (if i < 121 then 252
              else 251))))
      else (if i < 184 then (if i < 152 then (if i < 137 then (if i < 128 then (if i < 125 then (if i < 124 then 250
                  else 249)
                else (if i < 127 then 248
                  else 247))
              else (if i < 131 then (if i < 130 then 246
                  else 245)
                else (if i < 134 then (if i < 133 then 244
                    else 243)
                  else (if i < 136 then 242
                    else 241))))
            else (if i < 143 then (if i < 140 then (if i < 139 then 240
                  else 239)
                else (if i < 142 then 238
                  else 237))
              else (if i < 146 then (if i < 145 then 236
                  else 235)
                else (if i < 149 then (if i < 148 then 234
                    else 233)
                  else (if i < 151 then 232
                    else 231)))))
          else (if i < 168 then (if i < 160 then (if i < 155 then (if i < 154 then 230
                  else 229)
                else (if i < 157 then 228
                  else (if i < 159 then 227
                    else 226)))
              else (if i < 163 then (if i < 162 then 225
                  else 224)
                else (if i < 165 then 223
                  else (if i < 166 then 222
                    else 221))))
            else (if i < 175 then (if i < 171 then (if i < 169 then 220
                  else 219)
                else (if i < 172 then 218
                  else (if i < 174 then 217
                    else 216)))
              else (if i < 178 then (if i < 177 then 215
                  else 214)
                else (if i < 181 then (if i < 180 then 213
                    else 212)
                  else (if i < 183 then 211
                    else 210))))))
        else (if i < 214 then (if i < 199 then (if i < 190 then (if i < 187 then (if i < 186 then 209
                  else 208)
                else (if i < 189 then 207
                  else 206))
              else (if i < 193 then (if i < 192 then 205
                  else 204)
                else (if i < 196 then (if i < 195 then 203
                    else 202)
                  else (if i < 198 then 201
                    else 200))))
            else (if i < 205 then (if i < 202 then (if i < 201 then 199
                  else 198)
                else (if i < 204 then 197
                  else 196))
              else (if i < 208 then (if i < 207 then 195
                  else 194)
                else (if i < 211 then (if i < 210 then 193
                    else 192)
                  else (if i < 213 then 191
                    else 190)))))
          else (if i < 230 then (if i < 222 then (if i < 217 then (if i < 216 then 189
                  else 188)
                else (if i < 219 then 187
                  else (if i < 221 then 186
                    else 185)))
              else (if i < 225 then (if i < 224 then 184
                  else 183)
                else (if i < 227 then 182
                  else (if i < 228 then 181
                    else 180))))
            else (if i < 237 then (if i < 233 then (if i < 231 then 179
                  else 178)
                else (if i < 234 then 177
                  else (if i < 236 then 176
                    else 175)))
              else (if i < 242 then (if i < 239 then 174
                  else (if i < 240 then 173
                    else 172))
                else (if i < 243 then 171
                  else (if i < 245 then 170
                    else 169))))))))
    else (if i < 371 then (if i < 332 then (if i < 254 then (if i < 249 then 168
            else (if i < 251 then 167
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
          else (if i < 361 then (if i < 356 then (if i < 353 then (if i < 352 then 145
                  else 144)
                else (if i < 354 then 143
                  else (if i < 355 then 142
                    else 141)))
              else (if i < 358 then (if i < 357 then 140
                  else 139)
                else (if i < 359 then 138
                  else (if i < 360 then 137
                    else 136))))
            else (if i < 366 then (if i < 363 then (if i < 362 then 135
                  else 134)
                else (if i < 364 then 133
                  else (if i < 365 then 132
                    else 131)))
              else (if i < 368 then (if i < 367 then 130
                  else 129)
                else (if i < 369 then 128
                  else (if i < 370 then 127
                    else 126)))))))
      else (if i < 433 then (if i < 402 then (if i < 386 then (if i < 378 then (if i < 374 then (if i < 372 then 125
                  else (if i < 373 then 124
                    else 123))
                else (if i < 376 then (if i < 375 then 122
                    else 121)
                  else (if i < 377 then 120
                    else 119)))
              else (if i < 382 then (if i < 380 then (if i < 379 then 118
                    else 117)
                  else (if i < 381 then 116
                    else 115))
                else (if i < 384 then (if i < 383 then 114
                    else 113)
                  else (if i < 385 then 112
                    else 111))))
            else (if i < 394 then (if i < 390 then (if i < 388 then (if i < 387 then 110
                    else 109)
                  else (if i < 389 then 108
                    else 107))
                else (if i < 392 then (if i < 391 then 106
                    else 105)
                  else (if i < 393 then 104
                    else 103)))
              else (if i < 398 then (if i < 396 then (if i < 395 then 102
                    else 101)
                  else (if i < 397 then 100
                    else 99))
                else (if i < 400 then (if i < 399 then 98
                    else 97)
                  else (if i < 401 then 96
                    else 95)))))
          else (if i < 417 then (if i < 409 then (if i < 405 then (if i < 403 then 94
                  else (if i < 404 then 93
                    else 92))
                else (if i < 407 then (if i < 406 then 91
                    else 90)
                  else (if i < 408 then 89
                    else 88)))
              else (if i < 413 then (if i < 411 then (if i < 410 then 87
                    else 86)
                  else (if i < 412 then 85
                    else 84))
                else (if i < 415 then (if i < 414 then 83
                    else 82)
                  else (if i < 416 then 81
                    else 80))))
            else (if i < 425 then (if i < 421 then (if i < 419 then (if i < 418 then 79
                    else 78)
                  else (if i < 420 then 77
                    else 76))
                else (if i < 423 then (if i < 422 then 75
                    else 74)
                  else (if i < 424 then 73
                    else 72)))
              else (if i < 429 then (if i < 427 then (if i < 426 then 71
                    else 70)
                  else (if i < 428 then 69
                    else 68))
                else (if i < 431 then (if i < 430 then 67
                    else 66)
                  else (if i < 432 then 65
                    else 64))))))
        else (if i < 464 then (if i < 448 then (if i < 440 then (if i < 436 then (if i < 434 then 63
                  else (if i < 435 then 62
                    else 61))
                else (if i < 438 then (if i < 437 then 60
                    else 59)
                  else (if i < 439 then 58
                    else 57)))
              else (if i < 444 then (if i < 442 then (if i < 441 then 56
                    else 55)
                  else (if i < 443 then 54
                    else 53))
                else (if i < 446 then (if i < 445 then 52
                    else 51)
                  else (if i < 447 then 50
                    else 49))))
            else (if i < 456 then (if i < 452 then (if i < 450 then (if i < 449 then 48
                    else 47)
                  else (if i < 451 then 46
                    else 45))
                else (if i < 454 then (if i < 453 then 44
                    else 43)
                  else (if i < 455 then 42
                    else 41)))
              else (if i < 460 then (if i < 458 then (if i < 457 then 40
                    else 39)
                  else (if i < 459 then 38
                    else 37))
                else (if i < 462 then (if i < 461 then 36
                    else 35)
                  else (if i < 463 then 34
                    else 33)))))
          else (if i < 479 then (if i < 471 then (if i < 467 then (if i < 465 then 32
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
/-- Free-form DP envelope (balanced `if` tree, `O(log S)` lookups). -/
def env510PostW (i : Nat) : Nat :=
  if 510 ≤ i then 2 else
  (if i < 255 then (if i < 142 then 258
      else (if i < 198 then (if i < 169 then (if i < 155 then (if i < 148 then (if i < 145 then (if i < 143 then 257
                  else 256)
                else (if i < 146 then 255
                  else 254))
              else (if i < 151 then (if i < 149 then 253
                  else 252)
                else (if i < 152 then 251
                  else (if i < 154 then 250
                    else 249))))
            else (if i < 161 then (if i < 158 then (if i < 157 then 248
                  else 247)
                else (if i < 160 then 246
                  else 245))
              else (if i < 164 then (if i < 163 then 244
                  else 243)
                else (if i < 166 then 242
                  else (if i < 167 then 241
                    else 240)))))
          else (if i < 183 then (if i < 175 then (if i < 172 then (if i < 171 then 239
                  else 238)
                else (if i < 174 then 237
                  else 236))
              else (if i < 178 then (if i < 177 then 235
                  else 234)
                else (if i < 180 then 233
                  else (if i < 181 then 232
                    else 231))))
            else (if i < 190 then (if i < 186 then (if i < 184 then 230
                  else 229)
                else (if i < 187 then 228
                  else (if i < 189 then 227
                    else 226)))
              else (if i < 193 then (if i < 192 then 225
                  else 224)
                else (if i < 195 then 223
                  else (if i < 196 then 222
                    else 221))))))
        else (if i < 226 then (if i < 211 then (if i < 204 then (if i < 201 then (if i < 199 then 220
                  else 219)
                else (if i < 202 then 218
                  else 217))
              else (if i < 207 then (if i < 205 then 216
                  else 215)
                else (if i < 208 then 214
                  else (if i < 210 then 213
                    else 212))))
            else (if i < 217 then (if i < 214 then (if i < 213 then 211
                  else 210)
                else (if i < 216 then 209
                  else 208))
              else (if i < 220 then (if i < 219 then 207
                  else 206)
                else (if i < 223 then (if i < 222 then 205
                    else 204)
                  else (if i < 225 then 203
                    else 202)))))
          else (if i < 240 then (if i < 233 then (if i < 229 then (if i < 228 then 201
                  else 200)
                else (if i < 231 then 199
                  else 198))
              else (if i < 236 then (if i < 234 then 197
                  else 196)
                else (if i < 237 then 195
                  else (if i < 239 then 194
                    else 193))))
            else (if i < 246 then (if i < 243 then (if i < 242 then 192
                  else 191)
                else (if i < 245 then 190
                  else 189))
              else (if i < 249 then (if i < 248 then 188
                  else 187)
                else (if i < 252 then (if i < 251 then 186
                    else 185)
                  else (if i < 254 then 184
                    else 183))))))))
    else (if i < 382 then (if i < 337 then (if i < 269 then (if i < 262 then (if i < 258 then (if i < 257 then 182
                else 181)
              else (if i < 260 then 180
                else 179))
            else (if i < 264 then 178
              else (if i < 266 then 177
                else 176)))
          else 175)
        else (if i < 359 then (if i < 348 then (if i < 342 then (if i < 339 then (if i < 338 then 174
                  else 173)
                else (if i < 340 then 172
                  else (if i < 341 then 171
                    else 170)))
              else (if i < 345 then (if i < 343 then 169
                  else (if i < 344 then 168
                    else 167))
                else (if i < 346 then 166
                  else (if i < 347 then 165
                    else 164))))
            else (if i < 353 then (if i < 350 then (if i < 349 then 163
                  else 162)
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
