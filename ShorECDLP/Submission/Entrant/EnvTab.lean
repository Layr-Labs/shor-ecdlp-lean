set_option maxRecDepth 100000

/-! Free-form `postW` envelope tables for the Skywalk tail kernels (DP-optimised), split out so they
elaborate in parallel with the `ECDSAAdd`/`StackBase` chain. -/

namespace ShorECDLP.Entrant.LocalKernel

/-- Free-form DP envelope (balanced `if` tree, `O(log S)` lookups). -/
def env460PostW (i : Nat) : Nat :=
  if 460 ≤ i then 2 else
  (if i < 226 then (if i < 112 then (if i < 56 then (if i < 55 then 258
          else 257)
        else (if i < 83 then (if i < 68 then (if i < 62 then (if i < 59 then (if i < 58 then 256
                  else 255)
                else (if i < 61 then 254
                  else 253))
              else (if i < 65 then (if i < 64 then 252
                  else 251)
                else (if i < 67 then 250
                  else 249)))
            else (if i < 74 then (if i < 71 then (if i < 70 then 248
                  else 247)
                else (if i < 73 then 246
                  else 245))
              else (if i < 77 then (if i < 76 then 244
                  else 243)
                else (if i < 80 then (if i < 79 then 242
                    else 241)
                  else (if i < 82 then 240
                    else 239)))))
          else (if i < 97 then (if i < 90 then (if i < 85 then 238
                else (if i < 87 then 237
                  else (if i < 88 then 236
                    else 235)))
              else (if i < 93 then (if i < 91 then 234
                  else 233)
                else (if i < 94 then 232
                  else (if i < 96 then 231
                    else 230))))
            else (if i < 103 then (if i < 100 then (if i < 99 then 229
                  else 228)
                else (if i < 102 then 227
                  else 226))
              else (if i < 106 then (if i < 105 then 225
                  else 224)
                else (if i < 109 then (if i < 108 then 223
                    else 222)
                  else (if i < 111 then 221
                    else 220)))))))
      else (if i < 168 then (if i < 139 then (if i < 124 then (if i < 118 then (if i < 115 then (if i < 114 then 219
                  else 218)
                else (if i < 117 then 217
                  else 216))
              else (if i < 121 then (if i < 120 then 215
                  else 214)
                else (if i < 123 then 213
                  else 212)))
            else (if i < 130 then (if i < 127 then (if i < 126 then 211
                  else 210)
                else (if i < 129 then 209
                  else 208))
              else (if i < 133 then (if i < 132 then 207
                  else 206)
                else (if i < 136 then (if i < 135 then 205
                    else 204)
                  else (if i < 138 then 203
                    else 202)))))
          else (if i < 153 then (if i < 146 then (if i < 142 then (if i < 141 then 201
                  else 200)
                else (if i < 144 then 199
                  else 198))
              else (if i < 149 then (if i < 147 then 197
                  else 196)
                else (if i < 150 then 195
                  else (if i < 152 then 194
                    else 193))))
            else (if i < 159 then (if i < 156 then (if i < 155 then 192
                  else 191)
                else (if i < 158 then 190
                  else 189))
              else (if i < 162 then (if i < 161 then 188
                  else 187)
                else (if i < 165 then (if i < 164 then 186
                    else 185)
                  else (if i < 167 then 184
                    else 183))))))
        else (if i < 197 then (if i < 182 then (if i < 174 then (if i < 171 then (if i < 170 then 182
                  else 181)
                else (if i < 173 then 180
                  else 179))
              else (if i < 177 then (if i < 176 then 178
                  else 177)
                else (if i < 179 then 176
                  else (if i < 180 then 175
                    else 174))))
            else (if i < 189 then (if i < 185 then (if i < 183 then 173
                  else 172)
                else (if i < 186 then 171
                  else (if i < 188 then 170
                    else 169)))
              else (if i < 192 then (if i < 191 then 168
                  else 167)
                else (if i < 194 then 166
                  else (if i < 195 then 165
                    else 164)))))
          else (if i < 211 then (if i < 204 then (if i < 200 then (if i < 198 then 163
                  else 162)
                else (if i < 201 then 161
                  else (if i < 203 then 160
                    else 159)))
              else (if i < 206 then 158
                else (if i < 208 then 157
                  else (if i < 209 then 156
                    else 155))))
            else (if i < 217 then (if i < 214 then (if i < 212 then 154
                  else 153)
                else (if i < 215 then 152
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
end ShorECDLP.Entrant.LocalKernel
