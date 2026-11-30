import Research.GridCover

namespace Research

-- Split phase boxes and witness times for the (2, 3, 5, 7) case.

private def cover2357 : PhaseCover :=
  .split 1 874
    (.split 2 524
      (.split 3 374
        (.split 1 437
          (.split 2 262
            (.split 3 187
              (.split 1 218
                (.time 4650)
                (.split 2 131
                  (.split 3 93
                    (.split 2 65
                      (.time 3900)
                      (.split 1 328
                        (.split 3 46 (.time 525) (.time 3853))
                        (.split 3 46 (.time 525) (.time 3853))))
                    (.time 3806))
                  (.split 3 93
                    (.split 1 328
                      (.split 3 46
                        (.time 525)
                        (.split 2 197
                          (.split 1 273
                            (.time 4603)
                            (.split 2 164
                              (.split 3 70
                                (.time 525)
                                (.split 1 301
                                  (.time 4579)
                                  (.split 2 148
                                    (.time 3829)
                                    (.split 3 82 (.time 4261) (.time 3817)))))
                              (.time 4245)))
                          (.time 1062)))
                      (.split 3 46
                        (.time 525)
                        (.split 2 197
                          (.split 2 164
                            (.split 1 383
                              (.split 3 70
                                (.time 525)
                                (.split 1 356
                                  (.split 2 148
                                    (.time 3829)
                                    (.split 3 82 (.time 4261) (.time 3817)))
                                  (.time 3493)))
                              (.time 1716))
                            (.time 4245))
                          (.time 4212))))
                    (.split 1 328
                      (.time 4556)
                      (.split 3 140
                        (.split 2 197
                          (.split 2 164
                            (.time 3806)
                            (.split 1 383
                              (.split 3 117
                                (.split 1 356
                                  (.split 3 105 (.time 4245) (.time 4544))
                                  (.split 3 105
                                    (.time 3493)
                                    (.split 2 181 (.time 3794) (.time 4228))))
                                (.time 3782))
                              (.split 3 117 (.time 3466) (.time 3782))))
                          (.split 1 383
                            (.split 3 117
                              (.time 4212)
                              (.split 2 230
                                (.split 1 356
                                  (.time 4532)
                                  (.split 2 214
                                    (.split 3 129 (.time 4212) (.time 3770))
                                    (.time 4195)))
                                (.time 4179)))
                            (.split 3 117
                              (.time 3466)
                              (.split 2 230
                                (.split 2 214
                                  (.split 1 410
                                    (.split 3 129 (.time 3466) (.time 3770))
                                    (.time 3439))
                                  (.time 4195))
                                (.time 4179)))))
                        (.split 2 197
                          (.time 3759)
                          (.split 1 383
                            (.time 4509)
                            (.split 3 164
                              (.split 2 230 (.time 3759) (.time 4179))
                              (.split 2 230
                                (.time 3735)
                                (.split 1 410
                                  (.time 4485)
                                  (.split 2 246 (.time 3735) (.time 4163))))))))))))
              (.time 4462))
            (.split 3 187 (.time 4147) (.time 4462)))
          (.split 2 262
            (.split 3 187 (.time 3412) (.time 3712))
            (.split 3 187
              (.time 3412)
              (.split 1 656
                (.split 2 393
                  (.split 3 281
                    (.split 1 547
                      (.split 3 234
                        (.split 2 328
                          (.split 1 492
                            (.split 2 295
                              (.split 3 211
                                (.split 1 465
                                  (.split 3 199
                                    (.time 4147)
                                    (.split 2 279 (.time 3700) (.time 4130)))
                                  (.time 3384))
                                (.time 3688))
                              (.time 4114))
                            (.time 3357))
                          (.time 4081))
                        (.split 2 328
                          (.split 1 492
                            (.split 2 295
                              (.time 3665)
                              (.split 3 258
                                (.split 1 465
                                  (.time 4415)
                                  (.split 3 246
                                    (.split 2 312 (.time 3665) (.time 4097))
                                    (.time 3653)))
                                (.time 3641)))
                            (.split 2 295
                              (.time 3665)
                              (.split 3 258
                                (.split 1 520
                                  (.split 3 246
                                    (.split 2 312 (.time 3665) (.time 4097))
                                    (.time 3653))
                                  (.time 3329))
                                (.time 3641))))
                          (.split 1 492
                            (.split 3 258 (.time 4081) (.time 4391))
                            (.split 3 258
                              (.time 4081)
                              (.split 2 361
                                (.split 1 520
                                  (.split 2 345 (.time 3641) (.time 4064))
                                  (.split 2 345 (.time 3641) (.time 4064)))
                                (.time 4048))))))
                      (.time 3302))
                    (.split 1 547
                      (.split 2 328
                        (.time 3618)
                        (.split 3 328
                          (.split 1 492
                            (.time 4368)
                            (.split 3 305
                              (.split 2 361
                                (.time 3618)
                                (.split 1 520
                                  (.time 4368)
                                  (.split 3 293
                                    (.time 4048)
                                    (.split 2 377 (.time 3606) (.time 4032)))))
                              (.time 2094)))
                          (.time 2071)))
                      (.split 2 328
                        (.time 1552)
                        (.split 3 328
                          (.split 1 602
                            (.split 3 305
                              (.split 2 361
                                (.time 3618)
                                (.split 1 575
                                  (.split 3 293
                                    (.time 3302)
                                    (.split 2 377 (.time 3606) (.time 4032)))
                                  (.time 3274)))
                              (.time 2094))
                            (.time 1497))
                          (.time 2071)))))
                  (.split 3 281
                    (.time 4016)
                    (.split 1 547
                      (.split 2 459
                        (.split 3 328 (.time 4016) (.time 2071))
                        (.time 800))
                      (.split 2 459
                        (.split 3 328 (.time 4016) (.time 2071))
                        (.time 3950)))))
                (.time 3193)))))
        (.split 1 437
          (.split 2 262 (.time 525) (.time 2100))
          (.split 2 262 (.time 525) (.time 2047))))
      (.split 3 374
        (.time 3900)
        (.split 1 437
          (.split 2 787 (.time 2100) (.time 525))
          (.split 2 787 (.time 2025) (.time 525)))))
    (.split 2 524
      (.split 3 374
        (.split 1 1312
          (.split 2 262 (.time 4725) (.time 3150))
          (.split 2 262 (.time 4650) (.time 3150)))
        (.time 1275))
      (.split 3 374
        (.split 1 1312
          (.split 2 787 (.time 3150) (.time 1650))
          (.split 2 787 (.time 900) (.time 4672)))
        (.split 1 1312
          (.split 2 787
            (.split 3 562
              (.split 1 1093
                (.time 2025)
                (.split 2 656
                  (.split 3 468
                    (.split 2 590
                      (.time 1275)
                      (.split 1 1203
                        (.split 3 421 (.time 3150) (.time 1228))
                        (.split 3 421 (.time 896) (.time 1228))))
                    (.time 1181))
                  (.split 3 468
                    (.split 1 1203
                      (.split 3 421
                        (.time 1653)
                        (.split 2 722
                          (.split 1 1148
                            (.time 1978)
                            (.split 2 689
                              (.split 3 445
                                (.time 1653)
                                (.split 1 1176
                                  (.time 1954)
                                  (.split 2 673
                                    (.time 1204)
                                    (.split 3 457 (.time 1636) (.time 1192)))))
                              (.time 1620)))
                          (.time 1587)))
                      (.split 3 421
                        (.time 896)
                        (.split 2 722
                          (.split 2 689
                            (.split 1 1258
                              (.split 3 445
                                (.time 896)
                                (.split 1 1231
                                  (.split 2 673
                                    (.time 1204)
                                    (.split 3 457 (.time 1636) (.time 1192)))
                                  (.time 868)))
                              (.time 841))
                            (.time 1620))
                          (.time 1587))))
                    (.split 1 1203
                      (.time 1931)
                      (.split 3 515
                        (.split 2 722
                          (.split 2 689
                            (.time 1181)
                            (.split 1 1258
                              (.split 3 492
                                (.split 1 1231
                                  (.split 3 480 (.time 1620) (.time 1919))
                                  (.split 3 480
                                    (.time 868)
                                    (.split 2 706 (.time 1169) (.time 1603))))
                                (.time 1157))
                              (.split 3 492 (.time 841) (.time 1157))))
                          (.split 1 1258
                            (.split 3 492
                              (.time 1587)
                              (.split 2 755
                                (.split 1 1231
                                  (.time 1907)
                                  (.split 2 739
                                    (.split 3 504 (.time 1587) (.time 1145))
                                    (.time 1570)))
                                (.time 1554)))
                            (.split 3 492
                              (.time 841)
                              (.split 2 755
                                (.split 2 739
                                  (.split 1 1285
                                    (.split 3 504 (.time 841) (.time 1145))
                                    (.time 814))
                                  (.time 1570))
                                (.time 1554)))))
                        (.split 2 722
                          (.time 1134)
                          (.split 1 1258
                            (.time 1884)
                            (.split 3 539
                              (.split 2 755 (.time 1134) (.time 1554))
                              (.split 2 755
                                (.time 1110)
                                (.split 1 1285
                                  (.time 1860)
                                  (.split 2 771 (.time 1110) (.time 1538))))))))))))
              (.time 1837))
            (.split 3 562 (.time 1522) (.time 1837)))
          (.split 2 787
            (.split 3 562 (.time 787) (.time 1087))
            (.split 3 562
              (.time 787)
              (.split 1 1531
                (.split 2 918
                  (.split 3 656
                    (.split 1 1422
                      (.split 3 609
                        (.split 2 853
                          (.split 1 1367
                            (.split 2 820
                              (.split 3 586
                                (.split 1 1340
                                  (.split 3 574
                                    (.time 1522)
                                    (.split 2 804 (.time 1075) (.time 1505)))
                                  (.time 759))
                                (.time 1063))
                              (.time 1489))
                            (.time 732))
                          (.time 1456))
                        (.split 2 853
                          (.split 1 1367
                            (.split 2 820
                              (.time 1040)
                              (.split 3 633
                                (.split 1 1340
                                  (.time 1790)
                                  (.split 3 621
                                    (.split 2 837 (.time 1040) (.time 1472))
                                    (.time 1028)))
                                (.time 1016)))
                            (.split 2 820
                              (.time 1040)
                              (.split 3 633
                                (.split 1 1395
                                  (.split 3 621
                                    (.split 2 837 (.time 1040) (.time 1472))
                                    (.time 1028))
                                  (.time 704))
                                (.time 1016))))
                          (.split 1 1367
                            (.split 3 633 (.time 1456) (.time 1766))
                            (.split 3 633
                              (.time 1456)
                              (.split 2 886
                                (.split 1 1395
                                  (.split 2 870 (.time 1016) (.time 1439))
                                  (.split 2 870 (.time 1016) (.time 1439)))
                                (.time 1423))))))
                      (.time 677))
                    (.split 1 1422
                      (.split 2 853
                        (.time 993)
                        (.split 3 703
                          (.split 1 1367
                            (.time 1743)
                            (.split 3 680
                              (.split 2 886
                                (.time 993)
                                (.split 1 1395
                                  (.time 1743)
                                  (.split 3 668
                                    (.time 1423)
                                    (.split 2 902 (.time 981) (.time 1407)))))
                              (.time 969)))
                          (.time 946)))
                      (.split 2 853
                        (.time 993)
                        (.split 3 703
                          (.split 1 1477
                            (.split 3 680
                              (.split 2 886
                                (.time 993)
                                (.split 1 1450
                                  (.split 3 668
                                    (.time 677)
                                    (.split 2 902 (.time 981) (.time 1407)))
                                  (.time 649)))
                              (.time 969))
                            (.time 622))
                          (.time 946)))))
                  (.split 3 656
                    (.time 1391)
                    (.split 1 1422
                      (.split 2 984
                        (.split 3 703 (.time 1391) (.time 1696))
                        (.time 1325))
                      (.split 2 984
                        (.split 3 703 (.time 1391) (.time 4696))
                        (.time 1325)))))
                (.time 568)))))))

set_option maxHeartbeats 1000000 in
private theorem checked2357 : cover2357.check ![105, 70, 42, 30] = true := by
  decide +kernel

theorem shifted_2357 (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ,
      (1 / 5 : ℝ) ≤ |t * ((![2, 3, 5, 7] : Fin 4 → ℕ) i : ℝ) + s i - (m : ℝ)| := by
  exact shifted_of_checked_cover ![2, 3, 5, 7] ![105, 70, 42, 30] 1050 (by decide)
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) cover2357 checked2357 s

end Research
