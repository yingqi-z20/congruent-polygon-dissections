module
public import Hepta.Check28

/-! Each of the 343 batches covers 343 six-tuples.
The reductions are performed by the kernel, including the zero case.
The final theorem is independent of the code used to lay out the batches. -/

@[expose] public section
namespace Hepta.Q28

theorem combine {p : Nat → Bool} (a : p 0 = true) (b : p 1 = true)
    (c : p 2 = true) (d : p 3 = true) (e : p 4 = true) (f : p 5 = true)
    (g : p 6 = true) : all7 p = true := by rw [all7,a,b,c,d,e,f,g]; rfl

set_option maxHeartbeats 50000000

private theorem test000 : group 0 0 0 = true := by decide +kernel
private theorem test001 : group 0 0 1 = true := by decide +kernel
private theorem test002 : group 0 0 2 = true := by decide +kernel
private theorem test003 : group 0 0 3 = true := by decide +kernel
private theorem test004 : group 0 0 4 = true := by decide +kernel
private theorem test005 : group 0 0 5 = true := by decide +kernel
private theorem test006 : group 0 0 6 = true := by decide +kernel
private theorem row00 : all7 (group 0 0) = true := by
  apply combine
  · exact test000
  · exact test001
  · exact test002
  · exact test003
  · exact test004
  · exact test005
  · exact test006

private theorem test010 : group 0 1 0 = true := by decide +kernel
private theorem test011 : group 0 1 1 = true := by decide +kernel
private theorem test012 : group 0 1 2 = true := by decide +kernel
private theorem test013 : group 0 1 3 = true := by decide +kernel
private theorem test014 : group 0 1 4 = true := by decide +kernel
private theorem test015 : group 0 1 5 = true := by decide +kernel
private theorem test016 : group 0 1 6 = true := by decide +kernel
private theorem row01 : all7 (group 0 1) = true := by
  apply combine
  · exact test010
  · exact test011
  · exact test012
  · exact test013
  · exact test014
  · exact test015
  · exact test016

private theorem test020 : group 0 2 0 = true := by decide +kernel
private theorem test021 : group 0 2 1 = true := by decide +kernel
private theorem test022 : group 0 2 2 = true := by decide +kernel
private theorem test023 : group 0 2 3 = true := by decide +kernel
private theorem test024 : group 0 2 4 = true := by decide +kernel
private theorem test025 : group 0 2 5 = true := by decide +kernel
private theorem test026 : group 0 2 6 = true := by decide +kernel
private theorem row02 : all7 (group 0 2) = true := by
  apply combine
  · exact test020
  · exact test021
  · exact test022
  · exact test023
  · exact test024
  · exact test025
  · exact test026

private theorem test030 : group 0 3 0 = true := by decide +kernel
private theorem test031 : group 0 3 1 = true := by decide +kernel
private theorem test032 : group 0 3 2 = true := by decide +kernel
private theorem test033 : group 0 3 3 = true := by decide +kernel
private theorem test034 : group 0 3 4 = true := by decide +kernel
private theorem test035 : group 0 3 5 = true := by decide +kernel
private theorem test036 : group 0 3 6 = true := by decide +kernel
private theorem row03 : all7 (group 0 3) = true := by
  apply combine
  · exact test030
  · exact test031
  · exact test032
  · exact test033
  · exact test034
  · exact test035
  · exact test036

private theorem test040 : group 0 4 0 = true := by decide +kernel
private theorem test041 : group 0 4 1 = true := by decide +kernel
private theorem test042 : group 0 4 2 = true := by decide +kernel
private theorem test043 : group 0 4 3 = true := by decide +kernel
private theorem test044 : group 0 4 4 = true := by decide +kernel
private theorem test045 : group 0 4 5 = true := by decide +kernel
private theorem test046 : group 0 4 6 = true := by decide +kernel
private theorem row04 : all7 (group 0 4) = true := by
  apply combine
  · exact test040
  · exact test041
  · exact test042
  · exact test043
  · exact test044
  · exact test045
  · exact test046

private theorem test050 : group 0 5 0 = true := by decide +kernel
private theorem test051 : group 0 5 1 = true := by decide +kernel
private theorem test052 : group 0 5 2 = true := by decide +kernel
private theorem test053 : group 0 5 3 = true := by decide +kernel
private theorem test054 : group 0 5 4 = true := by decide +kernel
private theorem test055 : group 0 5 5 = true := by decide +kernel
private theorem test056 : group 0 5 6 = true := by decide +kernel
private theorem row05 : all7 (group 0 5) = true := by
  apply combine
  · exact test050
  · exact test051
  · exact test052
  · exact test053
  · exact test054
  · exact test055
  · exact test056

private theorem test060 : group 0 6 0 = true := by decide +kernel
private theorem test061 : group 0 6 1 = true := by decide +kernel
private theorem test062 : group 0 6 2 = true := by decide +kernel
private theorem test063 : group 0 6 3 = true := by decide +kernel
private theorem test064 : group 0 6 4 = true := by decide +kernel
private theorem test065 : group 0 6 5 = true := by decide +kernel
private theorem test066 : group 0 6 6 = true := by decide +kernel
private theorem row06 : all7 (group 0 6) = true := by
  apply combine
  · exact test060
  · exact test061
  · exact test062
  · exact test063
  · exact test064
  · exact test065
  · exact test066

private theorem page0 : (all7 fun b => all7 (group 0 b)) = true := by
  apply combine
  · exact row00
  · exact row01
  · exact row02
  · exact row03
  · exact row04
  · exact row05
  · exact row06

private theorem test100 : group 1 0 0 = true := by decide +kernel
private theorem test101 : group 1 0 1 = true := by decide +kernel
private theorem test102 : group 1 0 2 = true := by decide +kernel
private theorem test103 : group 1 0 3 = true := by decide +kernel
private theorem test104 : group 1 0 4 = true := by decide +kernel
private theorem test105 : group 1 0 5 = true := by decide +kernel
private theorem test106 : group 1 0 6 = true := by decide +kernel
private theorem row10 : all7 (group 1 0) = true := by
  apply combine
  · exact test100
  · exact test101
  · exact test102
  · exact test103
  · exact test104
  · exact test105
  · exact test106

private theorem test110 : group 1 1 0 = true := by decide +kernel
private theorem test111 : group 1 1 1 = true := by decide +kernel
private theorem test112 : group 1 1 2 = true := by decide +kernel
private theorem test113 : group 1 1 3 = true := by decide +kernel
private theorem test114 : group 1 1 4 = true := by decide +kernel
private theorem test115 : group 1 1 5 = true := by decide +kernel
private theorem test116 : group 1 1 6 = true := by decide +kernel
private theorem row11 : all7 (group 1 1) = true := by
  apply combine
  · exact test110
  · exact test111
  · exact test112
  · exact test113
  · exact test114
  · exact test115
  · exact test116

private theorem test120 : group 1 2 0 = true := by decide +kernel
private theorem test121 : group 1 2 1 = true := by decide +kernel
private theorem test122 : group 1 2 2 = true := by decide +kernel
private theorem test123 : group 1 2 3 = true := by decide +kernel
private theorem test124 : group 1 2 4 = true := by decide +kernel
private theorem test125 : group 1 2 5 = true := by decide +kernel
private theorem test126 : group 1 2 6 = true := by decide +kernel
private theorem row12 : all7 (group 1 2) = true := by
  apply combine
  · exact test120
  · exact test121
  · exact test122
  · exact test123
  · exact test124
  · exact test125
  · exact test126

private theorem test130 : group 1 3 0 = true := by decide +kernel
private theorem test131 : group 1 3 1 = true := by decide +kernel
private theorem test132 : group 1 3 2 = true := by decide +kernel
private theorem test133 : group 1 3 3 = true := by decide +kernel
private theorem test134 : group 1 3 4 = true := by decide +kernel
private theorem test135 : group 1 3 5 = true := by decide +kernel
private theorem test136 : group 1 3 6 = true := by decide +kernel
private theorem row13 : all7 (group 1 3) = true := by
  apply combine
  · exact test130
  · exact test131
  · exact test132
  · exact test133
  · exact test134
  · exact test135
  · exact test136

private theorem test140 : group 1 4 0 = true := by decide +kernel
private theorem test141 : group 1 4 1 = true := by decide +kernel
private theorem test142 : group 1 4 2 = true := by decide +kernel
private theorem test143 : group 1 4 3 = true := by decide +kernel
private theorem test144 : group 1 4 4 = true := by decide +kernel
private theorem test145 : group 1 4 5 = true := by decide +kernel
private theorem test146 : group 1 4 6 = true := by decide +kernel
private theorem row14 : all7 (group 1 4) = true := by
  apply combine
  · exact test140
  · exact test141
  · exact test142
  · exact test143
  · exact test144
  · exact test145
  · exact test146

private theorem test150 : group 1 5 0 = true := by decide +kernel
private theorem test151 : group 1 5 1 = true := by decide +kernel
private theorem test152 : group 1 5 2 = true := by decide +kernel
private theorem test153 : group 1 5 3 = true := by decide +kernel
private theorem test154 : group 1 5 4 = true := by decide +kernel
private theorem test155 : group 1 5 5 = true := by decide +kernel
private theorem test156 : group 1 5 6 = true := by decide +kernel
private theorem row15 : all7 (group 1 5) = true := by
  apply combine
  · exact test150
  · exact test151
  · exact test152
  · exact test153
  · exact test154
  · exact test155
  · exact test156

private theorem test160 : group 1 6 0 = true := by decide +kernel
private theorem test161 : group 1 6 1 = true := by decide +kernel
private theorem test162 : group 1 6 2 = true := by decide +kernel
private theorem test163 : group 1 6 3 = true := by decide +kernel
private theorem test164 : group 1 6 4 = true := by decide +kernel
private theorem test165 : group 1 6 5 = true := by decide +kernel
private theorem test166 : group 1 6 6 = true := by decide +kernel
private theorem row16 : all7 (group 1 6) = true := by
  apply combine
  · exact test160
  · exact test161
  · exact test162
  · exact test163
  · exact test164
  · exact test165
  · exact test166

private theorem page1 : (all7 fun b => all7 (group 1 b)) = true := by
  apply combine
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16

private theorem test200 : group 2 0 0 = true := by decide +kernel
private theorem test201 : group 2 0 1 = true := by decide +kernel
private theorem test202 : group 2 0 2 = true := by decide +kernel
private theorem test203 : group 2 0 3 = true := by decide +kernel
private theorem test204 : group 2 0 4 = true := by decide +kernel
private theorem test205 : group 2 0 5 = true := by decide +kernel
private theorem test206 : group 2 0 6 = true := by decide +kernel
private theorem row20 : all7 (group 2 0) = true := by
  apply combine
  · exact test200
  · exact test201
  · exact test202
  · exact test203
  · exact test204
  · exact test205
  · exact test206

private theorem test210 : group 2 1 0 = true := by decide +kernel
private theorem test211 : group 2 1 1 = true := by decide +kernel
private theorem test212 : group 2 1 2 = true := by decide +kernel
private theorem test213 : group 2 1 3 = true := by decide +kernel
private theorem test214 : group 2 1 4 = true := by decide +kernel
private theorem test215 : group 2 1 5 = true := by decide +kernel
private theorem test216 : group 2 1 6 = true := by decide +kernel
private theorem row21 : all7 (group 2 1) = true := by
  apply combine
  · exact test210
  · exact test211
  · exact test212
  · exact test213
  · exact test214
  · exact test215
  · exact test216

private theorem test220 : group 2 2 0 = true := by decide +kernel
private theorem test221 : group 2 2 1 = true := by decide +kernel
private theorem test222 : group 2 2 2 = true := by decide +kernel
private theorem test223 : group 2 2 3 = true := by decide +kernel
private theorem test224 : group 2 2 4 = true := by decide +kernel
private theorem test225 : group 2 2 5 = true := by decide +kernel
private theorem test226 : group 2 2 6 = true := by decide +kernel
private theorem row22 : all7 (group 2 2) = true := by
  apply combine
  · exact test220
  · exact test221
  · exact test222
  · exact test223
  · exact test224
  · exact test225
  · exact test226

private theorem test230 : group 2 3 0 = true := by decide +kernel
private theorem test231 : group 2 3 1 = true := by decide +kernel
private theorem test232 : group 2 3 2 = true := by decide +kernel
private theorem test233 : group 2 3 3 = true := by decide +kernel
private theorem test234 : group 2 3 4 = true := by decide +kernel
private theorem test235 : group 2 3 5 = true := by decide +kernel
private theorem test236 : group 2 3 6 = true := by decide +kernel
private theorem row23 : all7 (group 2 3) = true := by
  apply combine
  · exact test230
  · exact test231
  · exact test232
  · exact test233
  · exact test234
  · exact test235
  · exact test236

private theorem test240 : group 2 4 0 = true := by decide +kernel
private theorem test241 : group 2 4 1 = true := by decide +kernel
private theorem test242 : group 2 4 2 = true := by decide +kernel
private theorem test243 : group 2 4 3 = true := by decide +kernel
private theorem test244 : group 2 4 4 = true := by decide +kernel
private theorem test245 : group 2 4 5 = true := by decide +kernel
private theorem test246 : group 2 4 6 = true := by decide +kernel
private theorem row24 : all7 (group 2 4) = true := by
  apply combine
  · exact test240
  · exact test241
  · exact test242
  · exact test243
  · exact test244
  · exact test245
  · exact test246

private theorem test250 : group 2 5 0 = true := by decide +kernel
private theorem test251 : group 2 5 1 = true := by decide +kernel
private theorem test252 : group 2 5 2 = true := by decide +kernel
private theorem test253 : group 2 5 3 = true := by decide +kernel
private theorem test254 : group 2 5 4 = true := by decide +kernel
private theorem test255 : group 2 5 5 = true := by decide +kernel
private theorem test256 : group 2 5 6 = true := by decide +kernel
private theorem row25 : all7 (group 2 5) = true := by
  apply combine
  · exact test250
  · exact test251
  · exact test252
  · exact test253
  · exact test254
  · exact test255
  · exact test256

private theorem test260 : group 2 6 0 = true := by decide +kernel
private theorem test261 : group 2 6 1 = true := by decide +kernel
private theorem test262 : group 2 6 2 = true := by decide +kernel
private theorem test263 : group 2 6 3 = true := by decide +kernel
private theorem test264 : group 2 6 4 = true := by decide +kernel
private theorem test265 : group 2 6 5 = true := by decide +kernel
private theorem test266 : group 2 6 6 = true := by decide +kernel
private theorem row26 : all7 (group 2 6) = true := by
  apply combine
  · exact test260
  · exact test261
  · exact test262
  · exact test263
  · exact test264
  · exact test265
  · exact test266

private theorem page2 : (all7 fun b => all7 (group 2 b)) = true := by
  apply combine
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26

private theorem test300 : group 3 0 0 = true := by decide +kernel
private theorem test301 : group 3 0 1 = true := by decide +kernel
private theorem test302 : group 3 0 2 = true := by decide +kernel
private theorem test303 : group 3 0 3 = true := by decide +kernel
private theorem test304 : group 3 0 4 = true := by decide +kernel
private theorem test305 : group 3 0 5 = true := by decide +kernel
private theorem test306 : group 3 0 6 = true := by decide +kernel
private theorem row30 : all7 (group 3 0) = true := by
  apply combine
  · exact test300
  · exact test301
  · exact test302
  · exact test303
  · exact test304
  · exact test305
  · exact test306

private theorem test310 : group 3 1 0 = true := by decide +kernel
private theorem test311 : group 3 1 1 = true := by decide +kernel
private theorem test312 : group 3 1 2 = true := by decide +kernel
private theorem test313 : group 3 1 3 = true := by decide +kernel
private theorem test314 : group 3 1 4 = true := by decide +kernel
private theorem test315 : group 3 1 5 = true := by decide +kernel
private theorem test316 : group 3 1 6 = true := by decide +kernel
private theorem row31 : all7 (group 3 1) = true := by
  apply combine
  · exact test310
  · exact test311
  · exact test312
  · exact test313
  · exact test314
  · exact test315
  · exact test316

private theorem test320 : group 3 2 0 = true := by decide +kernel
private theorem test321 : group 3 2 1 = true := by decide +kernel
private theorem test322 : group 3 2 2 = true := by decide +kernel
private theorem test323 : group 3 2 3 = true := by decide +kernel
private theorem test324 : group 3 2 4 = true := by decide +kernel
private theorem test325 : group 3 2 5 = true := by decide +kernel
private theorem test326 : group 3 2 6 = true := by decide +kernel
private theorem row32 : all7 (group 3 2) = true := by
  apply combine
  · exact test320
  · exact test321
  · exact test322
  · exact test323
  · exact test324
  · exact test325
  · exact test326

private theorem test330 : group 3 3 0 = true := by decide +kernel
private theorem test331 : group 3 3 1 = true := by decide +kernel
private theorem test332 : group 3 3 2 = true := by decide +kernel
private theorem test333 : group 3 3 3 = true := by decide +kernel
private theorem test334 : group 3 3 4 = true := by decide +kernel
private theorem test335 : group 3 3 5 = true := by decide +kernel
private theorem test336 : group 3 3 6 = true := by decide +kernel
private theorem row33 : all7 (group 3 3) = true := by
  apply combine
  · exact test330
  · exact test331
  · exact test332
  · exact test333
  · exact test334
  · exact test335
  · exact test336

private theorem test340 : group 3 4 0 = true := by decide +kernel
private theorem test341 : group 3 4 1 = true := by decide +kernel
private theorem test342 : group 3 4 2 = true := by decide +kernel
private theorem test343 : group 3 4 3 = true := by decide +kernel
private theorem test344 : group 3 4 4 = true := by decide +kernel
private theorem test345 : group 3 4 5 = true := by decide +kernel
private theorem test346 : group 3 4 6 = true := by decide +kernel
private theorem row34 : all7 (group 3 4) = true := by
  apply combine
  · exact test340
  · exact test341
  · exact test342
  · exact test343
  · exact test344
  · exact test345
  · exact test346

private theorem test350 : group 3 5 0 = true := by decide +kernel
private theorem test351 : group 3 5 1 = true := by decide +kernel
private theorem test352 : group 3 5 2 = true := by decide +kernel
private theorem test353 : group 3 5 3 = true := by decide +kernel
private theorem test354 : group 3 5 4 = true := by decide +kernel
private theorem test355 : group 3 5 5 = true := by decide +kernel
private theorem test356 : group 3 5 6 = true := by decide +kernel
private theorem row35 : all7 (group 3 5) = true := by
  apply combine
  · exact test350
  · exact test351
  · exact test352
  · exact test353
  · exact test354
  · exact test355
  · exact test356

private theorem test360 : group 3 6 0 = true := by decide +kernel
private theorem test361 : group 3 6 1 = true := by decide +kernel
private theorem test362 : group 3 6 2 = true := by decide +kernel
private theorem test363 : group 3 6 3 = true := by decide +kernel
private theorem test364 : group 3 6 4 = true := by decide +kernel
private theorem test365 : group 3 6 5 = true := by decide +kernel
private theorem test366 : group 3 6 6 = true := by decide +kernel
private theorem row36 : all7 (group 3 6) = true := by
  apply combine
  · exact test360
  · exact test361
  · exact test362
  · exact test363
  · exact test364
  · exact test365
  · exact test366

private theorem page3 : (all7 fun b => all7 (group 3 b)) = true := by
  apply combine
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36

private theorem test400 : group 4 0 0 = true := by decide +kernel
private theorem test401 : group 4 0 1 = true := by decide +kernel
private theorem test402 : group 4 0 2 = true := by decide +kernel
private theorem test403 : group 4 0 3 = true := by decide +kernel
private theorem test404 : group 4 0 4 = true := by decide +kernel
private theorem test405 : group 4 0 5 = true := by decide +kernel
private theorem test406 : group 4 0 6 = true := by decide +kernel
private theorem row40 : all7 (group 4 0) = true := by
  apply combine
  · exact test400
  · exact test401
  · exact test402
  · exact test403
  · exact test404
  · exact test405
  · exact test406

private theorem test410 : group 4 1 0 = true := by decide +kernel
private theorem test411 : group 4 1 1 = true := by decide +kernel
private theorem test412 : group 4 1 2 = true := by decide +kernel
private theorem test413 : group 4 1 3 = true := by decide +kernel
private theorem test414 : group 4 1 4 = true := by decide +kernel
private theorem test415 : group 4 1 5 = true := by decide +kernel
private theorem test416 : group 4 1 6 = true := by decide +kernel
private theorem row41 : all7 (group 4 1) = true := by
  apply combine
  · exact test410
  · exact test411
  · exact test412
  · exact test413
  · exact test414
  · exact test415
  · exact test416

private theorem test420 : group 4 2 0 = true := by decide +kernel
private theorem test421 : group 4 2 1 = true := by decide +kernel
private theorem test422 : group 4 2 2 = true := by decide +kernel
private theorem test423 : group 4 2 3 = true := by decide +kernel
private theorem test424 : group 4 2 4 = true := by decide +kernel
private theorem test425 : group 4 2 5 = true := by decide +kernel
private theorem test426 : group 4 2 6 = true := by decide +kernel
private theorem row42 : all7 (group 4 2) = true := by
  apply combine
  · exact test420
  · exact test421
  · exact test422
  · exact test423
  · exact test424
  · exact test425
  · exact test426

private theorem test430 : group 4 3 0 = true := by decide +kernel
private theorem test431 : group 4 3 1 = true := by decide +kernel
private theorem test432 : group 4 3 2 = true := by decide +kernel
private theorem test433 : group 4 3 3 = true := by decide +kernel
private theorem test434 : group 4 3 4 = true := by decide +kernel
private theorem test435 : group 4 3 5 = true := by decide +kernel
private theorem test436 : group 4 3 6 = true := by decide +kernel
private theorem row43 : all7 (group 4 3) = true := by
  apply combine
  · exact test430
  · exact test431
  · exact test432
  · exact test433
  · exact test434
  · exact test435
  · exact test436

private theorem test440 : group 4 4 0 = true := by decide +kernel
private theorem test441 : group 4 4 1 = true := by decide +kernel
private theorem test442 : group 4 4 2 = true := by decide +kernel
private theorem test443 : group 4 4 3 = true := by decide +kernel
private theorem test444 : group 4 4 4 = true := by decide +kernel
private theorem test445 : group 4 4 5 = true := by decide +kernel
private theorem test446 : group 4 4 6 = true := by decide +kernel
private theorem row44 : all7 (group 4 4) = true := by
  apply combine
  · exact test440
  · exact test441
  · exact test442
  · exact test443
  · exact test444
  · exact test445
  · exact test446

private theorem test450 : group 4 5 0 = true := by decide +kernel
private theorem test451 : group 4 5 1 = true := by decide +kernel
private theorem test452 : group 4 5 2 = true := by decide +kernel
private theorem test453 : group 4 5 3 = true := by decide +kernel
private theorem test454 : group 4 5 4 = true := by decide +kernel
private theorem test455 : group 4 5 5 = true := by decide +kernel
private theorem test456 : group 4 5 6 = true := by decide +kernel
private theorem row45 : all7 (group 4 5) = true := by
  apply combine
  · exact test450
  · exact test451
  · exact test452
  · exact test453
  · exact test454
  · exact test455
  · exact test456

private theorem test460 : group 4 6 0 = true := by decide +kernel
private theorem test461 : group 4 6 1 = true := by decide +kernel
private theorem test462 : group 4 6 2 = true := by decide +kernel
private theorem test463 : group 4 6 3 = true := by decide +kernel
private theorem test464 : group 4 6 4 = true := by decide +kernel
private theorem test465 : group 4 6 5 = true := by decide +kernel
private theorem test466 : group 4 6 6 = true := by decide +kernel
private theorem row46 : all7 (group 4 6) = true := by
  apply combine
  · exact test460
  · exact test461
  · exact test462
  · exact test463
  · exact test464
  · exact test465
  · exact test466

private theorem page4 : (all7 fun b => all7 (group 4 b)) = true := by
  apply combine
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46

private theorem test500 : group 5 0 0 = true := by decide +kernel
private theorem test501 : group 5 0 1 = true := by decide +kernel
private theorem test502 : group 5 0 2 = true := by decide +kernel
private theorem test503 : group 5 0 3 = true := by decide +kernel
private theorem test504 : group 5 0 4 = true := by decide +kernel
private theorem test505 : group 5 0 5 = true := by decide +kernel
private theorem test506 : group 5 0 6 = true := by decide +kernel
private theorem row50 : all7 (group 5 0) = true := by
  apply combine
  · exact test500
  · exact test501
  · exact test502
  · exact test503
  · exact test504
  · exact test505
  · exact test506

private theorem test510 : group 5 1 0 = true := by decide +kernel
private theorem test511 : group 5 1 1 = true := by decide +kernel
private theorem test512 : group 5 1 2 = true := by decide +kernel
private theorem test513 : group 5 1 3 = true := by decide +kernel
private theorem test514 : group 5 1 4 = true := by decide +kernel
private theorem test515 : group 5 1 5 = true := by decide +kernel
private theorem test516 : group 5 1 6 = true := by decide +kernel
private theorem row51 : all7 (group 5 1) = true := by
  apply combine
  · exact test510
  · exact test511
  · exact test512
  · exact test513
  · exact test514
  · exact test515
  · exact test516

private theorem test520 : group 5 2 0 = true := by decide +kernel
private theorem test521 : group 5 2 1 = true := by decide +kernel
private theorem test522 : group 5 2 2 = true := by decide +kernel
private theorem test523 : group 5 2 3 = true := by decide +kernel
private theorem test524 : group 5 2 4 = true := by decide +kernel
private theorem test525 : group 5 2 5 = true := by decide +kernel
private theorem test526 : group 5 2 6 = true := by decide +kernel
private theorem row52 : all7 (group 5 2) = true := by
  apply combine
  · exact test520
  · exact test521
  · exact test522
  · exact test523
  · exact test524
  · exact test525
  · exact test526

private theorem test530 : group 5 3 0 = true := by decide +kernel
private theorem test531 : group 5 3 1 = true := by decide +kernel
private theorem test532 : group 5 3 2 = true := by decide +kernel
private theorem test533 : group 5 3 3 = true := by decide +kernel
private theorem test534 : group 5 3 4 = true := by decide +kernel
private theorem test535 : group 5 3 5 = true := by decide +kernel
private theorem test536 : group 5 3 6 = true := by decide +kernel
private theorem row53 : all7 (group 5 3) = true := by
  apply combine
  · exact test530
  · exact test531
  · exact test532
  · exact test533
  · exact test534
  · exact test535
  · exact test536

private theorem test540 : group 5 4 0 = true := by decide +kernel
private theorem test541 : group 5 4 1 = true := by decide +kernel
private theorem test542 : group 5 4 2 = true := by decide +kernel
private theorem test543 : group 5 4 3 = true := by decide +kernel
private theorem test544 : group 5 4 4 = true := by decide +kernel
private theorem test545 : group 5 4 5 = true := by decide +kernel
private theorem test546 : group 5 4 6 = true := by decide +kernel
private theorem row54 : all7 (group 5 4) = true := by
  apply combine
  · exact test540
  · exact test541
  · exact test542
  · exact test543
  · exact test544
  · exact test545
  · exact test546

private theorem test550 : group 5 5 0 = true := by decide +kernel
private theorem test551 : group 5 5 1 = true := by decide +kernel
private theorem test552 : group 5 5 2 = true := by decide +kernel
private theorem test553 : group 5 5 3 = true := by decide +kernel
private theorem test554 : group 5 5 4 = true := by decide +kernel
private theorem test555 : group 5 5 5 = true := by decide +kernel
private theorem test556 : group 5 5 6 = true := by decide +kernel
private theorem row55 : all7 (group 5 5) = true := by
  apply combine
  · exact test550
  · exact test551
  · exact test552
  · exact test553
  · exact test554
  · exact test555
  · exact test556

private theorem test560 : group 5 6 0 = true := by decide +kernel
private theorem test561 : group 5 6 1 = true := by decide +kernel
private theorem test562 : group 5 6 2 = true := by decide +kernel
private theorem test563 : group 5 6 3 = true := by decide +kernel
private theorem test564 : group 5 6 4 = true := by decide +kernel
private theorem test565 : group 5 6 5 = true := by decide +kernel
private theorem test566 : group 5 6 6 = true := by decide +kernel
private theorem row56 : all7 (group 5 6) = true := by
  apply combine
  · exact test560
  · exact test561
  · exact test562
  · exact test563
  · exact test564
  · exact test565
  · exact test566

private theorem page5 : (all7 fun b => all7 (group 5 b)) = true := by
  apply combine
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56

private theorem test600 : group 6 0 0 = true := by decide +kernel
private theorem test601 : group 6 0 1 = true := by decide +kernel
private theorem test602 : group 6 0 2 = true := by decide +kernel
private theorem test603 : group 6 0 3 = true := by decide +kernel
private theorem test604 : group 6 0 4 = true := by decide +kernel
private theorem test605 : group 6 0 5 = true := by decide +kernel
private theorem test606 : group 6 0 6 = true := by decide +kernel
private theorem row60 : all7 (group 6 0) = true := by
  apply combine
  · exact test600
  · exact test601
  · exact test602
  · exact test603
  · exact test604
  · exact test605
  · exact test606

private theorem test610 : group 6 1 0 = true := by decide +kernel
private theorem test611 : group 6 1 1 = true := by decide +kernel
private theorem test612 : group 6 1 2 = true := by decide +kernel
private theorem test613 : group 6 1 3 = true := by decide +kernel
private theorem test614 : group 6 1 4 = true := by decide +kernel
private theorem test615 : group 6 1 5 = true := by decide +kernel
private theorem test616 : group 6 1 6 = true := by decide +kernel
private theorem row61 : all7 (group 6 1) = true := by
  apply combine
  · exact test610
  · exact test611
  · exact test612
  · exact test613
  · exact test614
  · exact test615
  · exact test616

private theorem test620 : group 6 2 0 = true := by decide +kernel
private theorem test621 : group 6 2 1 = true := by decide +kernel
private theorem test622 : group 6 2 2 = true := by decide +kernel
private theorem test623 : group 6 2 3 = true := by decide +kernel
private theorem test624 : group 6 2 4 = true := by decide +kernel
private theorem test625 : group 6 2 5 = true := by decide +kernel
private theorem test626 : group 6 2 6 = true := by decide +kernel
private theorem row62 : all7 (group 6 2) = true := by
  apply combine
  · exact test620
  · exact test621
  · exact test622
  · exact test623
  · exact test624
  · exact test625
  · exact test626

private theorem test630 : group 6 3 0 = true := by decide +kernel
private theorem test631 : group 6 3 1 = true := by decide +kernel
private theorem test632 : group 6 3 2 = true := by decide +kernel
private theorem test633 : group 6 3 3 = true := by decide +kernel
private theorem test634 : group 6 3 4 = true := by decide +kernel
private theorem test635 : group 6 3 5 = true := by decide +kernel
private theorem test636 : group 6 3 6 = true := by decide +kernel
private theorem row63 : all7 (group 6 3) = true := by
  apply combine
  · exact test630
  · exact test631
  · exact test632
  · exact test633
  · exact test634
  · exact test635
  · exact test636

private theorem test640 : group 6 4 0 = true := by decide +kernel
private theorem test641 : group 6 4 1 = true := by decide +kernel
private theorem test642 : group 6 4 2 = true := by decide +kernel
private theorem test643 : group 6 4 3 = true := by decide +kernel
private theorem test644 : group 6 4 4 = true := by decide +kernel
private theorem test645 : group 6 4 5 = true := by decide +kernel
private theorem test646 : group 6 4 6 = true := by decide +kernel
private theorem row64 : all7 (group 6 4) = true := by
  apply combine
  · exact test640
  · exact test641
  · exact test642
  · exact test643
  · exact test644
  · exact test645
  · exact test646

private theorem test650 : group 6 5 0 = true := by decide +kernel
private theorem test651 : group 6 5 1 = true := by decide +kernel
private theorem test652 : group 6 5 2 = true := by decide +kernel
private theorem test653 : group 6 5 3 = true := by decide +kernel
private theorem test654 : group 6 5 4 = true := by decide +kernel
private theorem test655 : group 6 5 5 = true := by decide +kernel
private theorem test656 : group 6 5 6 = true := by decide +kernel
private theorem row65 : all7 (group 6 5) = true := by
  apply combine
  · exact test650
  · exact test651
  · exact test652
  · exact test653
  · exact test654
  · exact test655
  · exact test656

private theorem test660 : group 6 6 0 = true := by decide +kernel
private theorem test661 : group 6 6 1 = true := by decide +kernel
private theorem test662 : group 6 6 2 = true := by decide +kernel
private theorem test663 : group 6 6 3 = true := by decide +kernel
private theorem test664 : group 6 6 4 = true := by decide +kernel
private theorem test665 : group 6 6 5 = true := by decide +kernel
private theorem test666 : group 6 6 6 = true := by decide +kernel
private theorem row66 : all7 (group 6 6) = true := by
  apply combine
  · exact test660
  · exact test661
  · exact test662
  · exact test663
  · exact test664
  · exact test665
  · exact test666

private theorem page6 : (all7 fun b => all7 (group 6 b)) = true := by
  apply combine
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66

theorem checked : (all7 fun a => all7 fun b => all7 (group a b)) = true := by
  apply combine
  · exact page0
  · exact page1
  · exact page2
  · exact page3
  · exact page4
  · exact page5
  · exact page6

end Hepta.Q28

