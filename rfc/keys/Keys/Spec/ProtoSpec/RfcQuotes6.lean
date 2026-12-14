/-! Verbatim RFC quotes extracted from `Keys/Spec/ProtoSpec.lean` (part 6 of 11). -/

/- RFC text (verbatim):
SEC 2 2.4.2:
  2.4.2    Recommended Parameters secp256r1

  The verifiably random elliptic curve domain parameters over Fp secp256r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  §2 Recommended Elliptic Curve Domain Parameters over Fp                               Page 9 of 33
  2.5 Recommended 384-bit Elliptic Curve Domain Parameters over Fp          SEC 2 (Draft) Ver. 2.0

          p = FFFFFFFF 00000001 00000000 00000000 00000000 FFFFFFFF FFFFFFFF
                FFFFFFFF
            = 2224 (232 − 1) + 2192 + 296 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

          a = FFFFFFFF 00000001 00000000 00000000 00000000 FFFFFFFF FFFFFFFF
                FFFFFFFC
          b = 5AC635D8 AA3A93E7 B3EBBD55 769886BC 651D06B0 CC53B0F6 3BCE3C3E
                27D2604B
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

          S = C49D3608 86E70493 6A6678E1 139D26B7 819F7E90
  The base point G in compressed form is:

          G =           03 6B17D1F2 E12C4247 F8BCE6E5 63A440F2 77037D81 2DEB33A0
                  F4A13945 D898C296
  and in uncompressed form is:

          G =           04 6B17D1F2 E12C4247 F8BCE6E5 63A440F2 77037D81 2DEB33A0
                  F4A13945 D898C296 4FE342E2 FE1A7F9B 8EE7EB4A 7C0F9E16 2BCE3357
                  6B315ECE CBB64068 37BF51F5
  Finally the order n of G and the cofactor are:

          n = FFFFFFFF 00000000 FFFFFFFF FFFFFFFF BCE6FAAD A7179E84 F3B9CAC2
                  FC632551
          h = 01

SEC 2 2.5.1:
  2.5.1    Recommended Parameters secp384r1

  The verifiably random elliptic curve domain parameters over Fp secp384r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  Page 10 of 33                       §2 Recommended Elliptic Curve Domain Parameters over Fp
  SEC 2 (Draft) Ver. 2.0    2.6 Recommended 521-bit Elliptic Curve Domain Parameters over Fp

          p = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                FFFFFFFE FFFFFFFF 00000000 00000000 FFFFFFFF
            = 2384 − 2128 − 296 + 232 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

          a = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                FFFFFFFE FFFFFFFF 00000000 00000000 FFFFFFFC
          b = B3312FA7 E23EE7E4 988E056B E3F82D19 181D9C6E FE814112 0314088F
                5013875A C656398D 8A2ED19D 2A85C8ED D3EC2AEF
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

          S = A335926A A319A27A 1D00896A 6773A482 7ACDAC73
  The base point G in compressed form is:

          G =         03 AA87CA22 BE8B0537 8EB1C71E F320AD74 6E1D3B62 8BA79B98
                59F741E0 82542A38 5502F25D BF55296C 3A545E38 72760AB7
  and in uncompressed form is:

          G =         04 AA87CA22 BE8B0537 8EB1C71E F320AD74 6E1D3B62 8BA79B98
                59F741E0 82542A38 5502F25D BF55296C 3A545E38 72760AB7 3617DE4A
                96262C6F 5D9E98BF 9292DC29 F8F41DBD 289A147C E9DA3113 B5F0B8C0
                0A60B1CE 1D7E819D 7A431D7C 90EA0E5F
  Finally the order n of G and the cofactor are:

          n = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF C7634D81
                F4372DDF 581A0DB2 48B0A77A ECEC196A CCC52973
          h =         01

SEC 2 2.6.1:
  2.6.1    Recommended Parameters secp521r1

  The verifiably random elliptic curve domain parameters over Fp secp521r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  §2 Recommended Elliptic Curve Domain Parameters over Fp                           Page 11 of 33
  2.6 Recommended 521-bit Elliptic Curve Domain Parameters over Fp       SEC 2 (Draft) Ver. 2.0

        p =          01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF
           = 2521 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

        a =          01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFC
        b =          0051 953EB961 8E1C9A1F 929A21A0 B68540EE A2DA725B 99B315F3
               B8B48991 8EF109E1 56193951 EC7E937B 1652C0BD 3BB1BF07 3573DF88
               3D2C34F1 EF451FD4 6B503F00
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

        S = D09E8800 291CB853 96CC6717 393284AA A0DA64BA
  The base point G in compressed form is:

        G =         0200C6 858E06B7 0404E9CD 9E3ECB66 2395B442 9C648139 053FB521
                  F828AF60 6B4D3DBA A14B5E77 EFE75928 FE1DC127 A2FFA8DE 3348B3C1
                  856A429B F97E7E31 C2E5BD66
  and in uncompressed form is:

        G =             04 00C6858E 06B70404 E9CD9E3E CB662395 B4429C64 8139053F
                  B521F828 AF606B4D 3DBAA14B 5E77EFE7 5928FE1D C127A2FF A8DE3348
                  B3C1856A 429BF97E 7E31C2E5 BD660118 39296A78 9A3BC004 5C8A5FB4
                  2C7D1BD9 98F54449 579B4468 17AFBD17 273E662C 97EE7299 5EF42640
                  C550B901 3FAD0761 353C7086 A272C240 88BE9476 9FD16650
  Finally the order n of G and the cofactor are:

        n =           01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                  FFFFFFFF FFFFFFFA 51868783 BF2F966B 7FCC0148 F709A5D0 3BB5C9B8
                  899C47AE BB6FB71E 91386409
        h =             01

  Page 12 of 33                      §2 Recommended Elliptic Curve Domain Parameters over Fp
  SEC 2 (Draft) Ver. 2.0
-/

/- RFC text (verbatim):
SEC 2 2.4:
  2.4     Recommended 256-bit Elliptic Curve Domain Parameters over Fp
  This section specifies the two recommended 256-bit elliptic curve domain parameters over Fp in
  this document: parameters secp256k1 associated with a Koblitz curve, and verifiably random
  parameters secp256r1.
  Section 2.4.1 specifies the elliptic curve domain parameters secp256k1, and Section 2.4.2 specifies
  the elliptic curve domain parameters secp256r1.
-/

/- RFC text (verbatim):
SEC 2 2.4.2:
  2.4.2    Recommended Parameters secp256r1

  The verifiably random elliptic curve domain parameters over Fp secp256r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  §2 Recommended Elliptic Curve Domain Parameters over Fp                               Page 9 of 33
  2.5 Recommended 384-bit Elliptic Curve Domain Parameters over Fp          SEC 2 (Draft) Ver. 2.0

          p = FFFFFFFF 00000001 00000000 00000000 00000000 FFFFFFFF FFFFFFFF
                FFFFFFFF
            = 2224 (232 − 1) + 2192 + 296 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

          a = FFFFFFFF 00000001 00000000 00000000 00000000 FFFFFFFF FFFFFFFF
                FFFFFFFC
          b = 5AC635D8 AA3A93E7 B3EBBD55 769886BC 651D06B0 CC53B0F6 3BCE3C3E
                27D2604B
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

          S = C49D3608 86E70493 6A6678E1 139D26B7 819F7E90
  The base point G in compressed form is:

          G =           03 6B17D1F2 E12C4247 F8BCE6E5 63A440F2 77037D81 2DEB33A0
                  F4A13945 D898C296
  and in uncompressed form is:

          G =           04 6B17D1F2 E12C4247 F8BCE6E5 63A440F2 77037D81 2DEB33A0
                  F4A13945 D898C296 4FE342E2 FE1A7F9B 8EE7EB4A 7C0F9E16 2BCE3357
                  6B315ECE CBB64068 37BF51F5
  Finally the order n of G and the cofactor are:

          n = FFFFFFFF 00000000 FFFFFFFF FFFFFFFF BCE6FAAD A7179E84 F3B9CAC2
                  FC632551
          h = 01

SEC 2 2.5.1:
  2.5.1    Recommended Parameters secp384r1

  The verifiably random elliptic curve domain parameters over Fp secp384r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  Page 10 of 33                       §2 Recommended Elliptic Curve Domain Parameters over Fp
  SEC 2 (Draft) Ver. 2.0    2.6 Recommended 521-bit Elliptic Curve Domain Parameters over Fp

          p = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                FFFFFFFE FFFFFFFF 00000000 00000000 FFFFFFFF
            = 2384 − 2128 − 296 + 232 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

          a = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                FFFFFFFE FFFFFFFF 00000000 00000000 FFFFFFFC
          b = B3312FA7 E23EE7E4 988E056B E3F82D19 181D9C6E FE814112 0314088F
                5013875A C656398D 8A2ED19D 2A85C8ED D3EC2AEF
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

          S = A335926A A319A27A 1D00896A 6773A482 7ACDAC73
  The base point G in compressed form is:

          G =         03 AA87CA22 BE8B0537 8EB1C71E F320AD74 6E1D3B62 8BA79B98
                59F741E0 82542A38 5502F25D BF55296C 3A545E38 72760AB7
  and in uncompressed form is:

          G =         04 AA87CA22 BE8B0537 8EB1C71E F320AD74 6E1D3B62 8BA79B98
                59F741E0 82542A38 5502F25D BF55296C 3A545E38 72760AB7 3617DE4A
                96262C6F 5D9E98BF 9292DC29 F8F41DBD 289A147C E9DA3113 B5F0B8C0
                0A60B1CE 1D7E819D 7A431D7C 90EA0E5F
  Finally the order n of G and the cofactor are:

          n = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF C7634D81
                F4372DDF 581A0DB2 48B0A77A ECEC196A CCC52973
          h =         01

SEC 2 2.6.1:
  2.6.1    Recommended Parameters secp521r1

  The verifiably random elliptic curve domain parameters over Fp secp521r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  §2 Recommended Elliptic Curve Domain Parameters over Fp                           Page 11 of 33
  2.6 Recommended 521-bit Elliptic Curve Domain Parameters over Fp       SEC 2 (Draft) Ver. 2.0

        p =          01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF
           = 2521 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

        a =          01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFC
        b =          0051 953EB961 8E1C9A1F 929A21A0 B68540EE A2DA725B 99B315F3
               B8B48991 8EF109E1 56193951 EC7E937B 1652C0BD 3BB1BF07 3573DF88
               3D2C34F1 EF451FD4 6B503F00
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

        S = D09E8800 291CB853 96CC6717 393284AA A0DA64BA
  The base point G in compressed form is:

        G =         0200C6 858E06B7 0404E9CD 9E3ECB66 2395B442 9C648139 053FB521
                  F828AF60 6B4D3DBA A14B5E77 EFE75928 FE1DC127 A2FFA8DE 3348B3C1
                  856A429B F97E7E31 C2E5BD66
  and in uncompressed form is:

        G =             04 00C6858E 06B70404 E9CD9E3E CB662395 B4429C64 8139053F
                  B521F828 AF606B4D 3DBAA14B 5E77EFE7 5928FE1D C127A2FF A8DE3348
                  B3C1856A 429BF97E 7E31C2E5 BD660118 39296A78 9A3BC004 5C8A5FB4
                  2C7D1BD9 98F54449 579B4468 17AFBD17 273E662C 97EE7299 5EF42640
                  C550B901 3FAD0761 353C7086 A272C240 88BE9476 9FD16650
  Finally the order n of G and the cofactor are:

        n =           01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                  FFFFFFFF FFFFFFFA 51868783 BF2F966B 7FCC0148 F709A5D0 3BB5C9B8
                  899C47AE BB6FB71E 91386409
        h =             01

  Page 12 of 33                      §2 Recommended Elliptic Curve Domain Parameters over Fp
  SEC 2 (Draft) Ver. 2.0
-/

/- RFC text (verbatim):
SEC 1 2.2.1:
  2.2.1   Elliptic Curves over Fp

  Let Fp be a prime finite field so that p is an odd prime number, and let a, b ∈ Fp satisfy 4a3 +27b2 6≡ 0
  (mod p). Then an elliptic curve E(Fp ) over Fp defined by the parameters a, b ∈ Fp consists of the
  set of solutions or points P = (x, y) for x, y ∈ Fp to the equation:
                                       y 2 ≡ x3 + ax + b   (mod p)
  together with an extra point O called the point at infinity. The equation y 2 ≡ x3 +ax+b (mod p) is
  called the defining equation of E(Fp ). For a given point P = (xP , yP ), xP is called the x-coordinate
  of P , and yP is called the y-coordinate of P .
  The number of points on E(Fp ) is denoted by #E(Fp ). The Hasse Theorem states that:
                                       √                       √
                             p + 1 − 2 p ≤ #E(Fp ) ≤ p + 1 + 2 p.

  It is possible to define an addition rule to add points on E. The addition rule is specified as follows:

  Page 6 of 138                                                         §2 Mathematical Foundations
  SEC 1 Ver. 2.0                                                                     2.2 Elliptic Curves

    1. Rule to add the point at infinity to itself:

                                                   O + O = O.

    2. Rule to add the point at infinity to any other point:

                             (x, y) + O = O + (x, y) = (x, y) for all (x, y) ∈ E(Fp ).

    3. Rule to add two points with the same x-coordinates when the points are either distinct or
       have y-coordinate 0:

                                   (x, y) + (x, −y) = O for all (x, y) ∈ E(Fp )

          — i.e. the negative of the point (x, y) is −(x, y) = (x, −y).

    4. Rule to add two points with different x-coordinates: Let (x1 , y1 ) ∈ E(Fp ) and (x2 , y2 ) ∈ E(Fp )
       be two points such that x1 6= x2 . Then (x1 , y1 ) + (x2 , y2 ) = (x3 , y3 ), where:
                                                                                     y2 − y1
            x3 ≡ λ2 − x1 − x2 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                     x2 − x1

    5. Rule to add a point to itself (double a point): Let (x1 , y1 ) ∈ E(Fp ) be a point with y1 6= 0.
       Then (x1 , y1 ) + (x1 , y1 ) = (x3 , y3 ), where:

                                                                                  3x21 + a
              x3 ≡ λ2 − 2x1 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                    2y1

  The set of points on E(Fp ) forms a group under this addition rule. Furthermore the group is
  abelian — meaning that P1 + P2 = P2 + P1 for all points P1 , P2 ∈ E(Fp ). Notice that the addition
  rule can always be computed efficiently using simple field arithmetic.
  Cryptographic schemes based on ECC rely on scalar multiplication of elliptic curve points. Given
  an integer k and a point P ∈ E(Fp ), scalar multiplication is the process of adding P to itself
  k times. The result of this scalar multiplication is denoted kP . Scalar multiplication of elliptic
  curve points can be computed efficiently using the addition rule together with the double-and-add
  algorithm or one of its variants.
-/

/- RFC text (verbatim):
SEC 1 2.2.1:
  2.2.1   Elliptic Curves over Fp

  Let Fp be a prime finite field so that p is an odd prime number, and let a, b ∈ Fp satisfy 4a3 +27b2 6≡ 0
  (mod p). Then an elliptic curve E(Fp ) over Fp defined by the parameters a, b ∈ Fp consists of the
  set of solutions or points P = (x, y) for x, y ∈ Fp to the equation:
                                       y 2 ≡ x3 + ax + b   (mod p)
  together with an extra point O called the point at infinity. The equation y 2 ≡ x3 +ax+b (mod p) is
  called the defining equation of E(Fp ). For a given point P = (xP , yP ), xP is called the x-coordinate
  of P , and yP is called the y-coordinate of P .
  The number of points on E(Fp ) is denoted by #E(Fp ). The Hasse Theorem states that:
                                       √                       √
                             p + 1 − 2 p ≤ #E(Fp ) ≤ p + 1 + 2 p.

  It is possible to define an addition rule to add points on E. The addition rule is specified as follows:

  Page 6 of 138                                                         §2 Mathematical Foundations
  SEC 1 Ver. 2.0                                                                     2.2 Elliptic Curves

    1. Rule to add the point at infinity to itself:

                                                   O + O = O.

    2. Rule to add the point at infinity to any other point:

                             (x, y) + O = O + (x, y) = (x, y) for all (x, y) ∈ E(Fp ).

    3. Rule to add two points with the same x-coordinates when the points are either distinct or
       have y-coordinate 0:

                                   (x, y) + (x, −y) = O for all (x, y) ∈ E(Fp )

          — i.e. the negative of the point (x, y) is −(x, y) = (x, −y).

    4. Rule to add two points with different x-coordinates: Let (x1 , y1 ) ∈ E(Fp ) and (x2 , y2 ) ∈ E(Fp )
       be two points such that x1 6= x2 . Then (x1 , y1 ) + (x2 , y2 ) = (x3 , y3 ), where:
                                                                                     y2 − y1
            x3 ≡ λ2 − x1 − x2 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                     x2 − x1

    5. Rule to add a point to itself (double a point): Let (x1 , y1 ) ∈ E(Fp ) be a point with y1 6= 0.
       Then (x1 , y1 ) + (x1 , y1 ) = (x3 , y3 ), where:

                                                                                  3x21 + a
              x3 ≡ λ2 − 2x1 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                    2y1

  The set of points on E(Fp ) forms a group under this addition rule. Furthermore the group is
  abelian — meaning that P1 + P2 = P2 + P1 for all points P1 , P2 ∈ E(Fp ). Notice that the addition
  rule can always be computed efficiently using simple field arithmetic.
  Cryptographic schemes based on ECC rely on scalar multiplication of elliptic curve points. Given
  an integer k and a point P ∈ E(Fp ), scalar multiplication is the process of adding P to itself
  k times. The result of this scalar multiplication is denoted kP . Scalar multiplication of elliptic
  curve points can be computed efficiently using the addition rule together with the double-and-add
  algorithm or one of its variants.
-/

/- RFC text (verbatim):
SEC 1 2.2.1:
  2.2.1   Elliptic Curves over Fp

  Let Fp be a prime finite field so that p is an odd prime number, and let a, b ∈ Fp satisfy 4a3 +27b2 6≡ 0
  (mod p). Then an elliptic curve E(Fp ) over Fp defined by the parameters a, b ∈ Fp consists of the
  set of solutions or points P = (x, y) for x, y ∈ Fp to the equation:
                                       y 2 ≡ x3 + ax + b   (mod p)
  together with an extra point O called the point at infinity. The equation y 2 ≡ x3 +ax+b (mod p) is
  called the defining equation of E(Fp ). For a given point P = (xP , yP ), xP is called the x-coordinate
  of P , and yP is called the y-coordinate of P .
  The number of points on E(Fp ) is denoted by #E(Fp ). The Hasse Theorem states that:
                                       √                       √
                             p + 1 − 2 p ≤ #E(Fp ) ≤ p + 1 + 2 p.

  It is possible to define an addition rule to add points on E. The addition rule is specified as follows:

  Page 6 of 138                                                         §2 Mathematical Foundations
  SEC 1 Ver. 2.0                                                                     2.2 Elliptic Curves

    1. Rule to add the point at infinity to itself:

                                                   O + O = O.

    2. Rule to add the point at infinity to any other point:

                             (x, y) + O = O + (x, y) = (x, y) for all (x, y) ∈ E(Fp ).

    3. Rule to add two points with the same x-coordinates when the points are either distinct or
       have y-coordinate 0:

                                   (x, y) + (x, −y) = O for all (x, y) ∈ E(Fp )

          — i.e. the negative of the point (x, y) is −(x, y) = (x, −y).

    4. Rule to add two points with different x-coordinates: Let (x1 , y1 ) ∈ E(Fp ) and (x2 , y2 ) ∈ E(Fp )
       be two points such that x1 6= x2 . Then (x1 , y1 ) + (x2 , y2 ) = (x3 , y3 ), where:
                                                                                     y2 − y1
            x3 ≡ λ2 − x1 − x2 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                     x2 − x1

    5. Rule to add a point to itself (double a point): Let (x1 , y1 ) ∈ E(Fp ) be a point with y1 6= 0.
       Then (x1 , y1 ) + (x1 , y1 ) = (x3 , y3 ), where:

                                                                                  3x21 + a
              x3 ≡ λ2 − 2x1 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                    2y1

  The set of points on E(Fp ) forms a group under this addition rule. Furthermore the group is
  abelian — meaning that P1 + P2 = P2 + P1 for all points P1 , P2 ∈ E(Fp ). Notice that the addition
  rule can always be computed efficiently using simple field arithmetic.
  Cryptographic schemes based on ECC rely on scalar multiplication of elliptic curve points. Given
  an integer k and a point P ∈ E(Fp ), scalar multiplication is the process of adding P to itself
  k times. The result of this scalar multiplication is denoted kP . Scalar multiplication of elliptic
  curve points can be computed efficiently using the addition rule together with the double-and-add
  algorithm or one of its variants.
-/

/- RFC text (verbatim):
SEC 1 2.3.3:
  2.3.3     Elliptic-Curve-Point-to-Octet-String Conversion

  Elliptic curve points should be converted to octet strings as described in this section. Informally,
  if point compression is being used, the idea is that the compressed y-coordinate is placed in the
  leftmost octet of the octet string along with an indication that point compression is on, and the
  x-coordinate is placed in the remainder of the octet string; otherwise if point compression is off,
  the leftmost octet indicates that point compression is off, and the remainder of the octet string
  contains the x-coordinate followed by the y-coordinate. Formally the conversion routine is specified
  as follows:
  Setup: Decide whether or not to represent points using point compression.
  Input: A point P on an elliptic curve over Fq defined by the field elements a, b.
  Output: An octet string M of length mlen octets where mlen = 1 if P = O, mlen = d(log2 q)/8e+1
  if P 6= O and point compression is used, and mlen = 2d(log2 q)/8e + 1 if P 6= O and point
  compression is not used.
  Actions: Convert P to an octet string M = M0 M1 . . . Mmlen−1 as follows:

    1. If P = O, output M = 0016 .

    2. If P = (xP , yP ) 6= O and point compression is being used, proceed as follows:

          2.1. Convert the field element xP to an octet string X of length d(log2 q)/8e octets using the
               conversion routine specified in Section 2.3.5.
          2.2. Derive from yP a single bit ỹP as follows (this allows the y-coordinate to be represented
               compactly using a single bit):
            2.2.1. If q = p is an odd prime, set ỹP = yP (mod 2).
            2.2.2. If q = 2m , set ỹP = 0 if xP = 0, otherwise compute z = zm−1 xm−1 + · · · + z1 x + z0
                   such that z = yP x−1P and set ỹP = z0 .

  Page 10 of 138                                                           §2 Mathematical Foundations
  SEC 1 Ver. 2.0                                                      2.3 Data Types and Conversions

          2.3. Assign the value 0216 to the single octet Y if ỹP = 0, or the value 0316 if ỹP = 1.
          2.4. Output M = Y k X.

    3. If P = (xP , yP ) 6= O and point compression is not being used, proceed as follows:

          3.1. Convert the field element xP to an octet string X of length d(log2 q)/8e octets using the
               conversion routine specified in Section 2.3.5.
          3.2. Convert the field element yP to an octet string Y of length d(log2 q)/8e octets using the
               conversion routine specified in Section 2.3.5.
          3.3. Output M = 0416 k X k Y .

RFC 5480 2.2:
  2.2.  Subject Public Key

     The subjectPublicKey from SubjectPublicKeyInfo is the ECC public key.
     ECC public keys have the following syntax:

       ECPoint ::= OCTET STRING

     Implementations of Elliptic Curve Cryptography according to this
     document MUST support the uncompressed form and MAY support the
     compressed form of the ECC public key.  The hybrid form of the ECC
     public key from [X9.62] MUST NOT be used.  As specified in [SEC1]:

        o The elliptic curve public key (a value of type ECPoint that is
          an OCTET STRING) is mapped to a subjectPublicKey (a value of
          type BIT STRING) as follows: the most significant bit of the
          OCTET STRING value becomes the most significant bit of the BIT
          STRING value, and so on; the least significant bit of the OCTET
          STRING becomes the least significant bit of the BIT STRING.
          Conversion routines are found in Sections 2.3.1 and 2.3.2 of
          [SEC1].

        o The first octet of the OCTET STRING indicates whether the key is
          compressed or uncompressed.  The uncompressed form is indicated
          by 0x04 and the compressed form is indicated by either 0x02 or
          0x03 (see 2.3.3 in [SEC1]).  The public key MUST be rejected if
          any other value is included in the first octet.
-/

/- RFC text (verbatim):
SEC 1 2.3.4:
  2.3.4     Octet-String-to-Elliptic-Curve-Point Conversion

  Octet strings should be converted to elliptic curve points as described in this section. Informally
  the idea is that, if the octet string represents a compressed point, the compressed y-coordinate is
  recovered from the leftmost octet, the x-coordinate is recovered from the remainder of the octet
  string, and then the point compression process is reversed; otherwise the leftmost octet of the octet
  string is removed, the x-coordinate is recovered from the left half of the remaining octet string,
  and the y-coordinate is recovered from the right half of the remaining octet string. Formally the
  conversion routine is specified as follows:
  Input: An elliptic curve over Fq defined by the field elements a, b, and an octet string M which is
  either the single octet 0016 , an octet string of length mlen = d(log2 q)/8e + 1, or an octet string of
  length mlen = 2d(log2 q)/8e + 1.
  Output: An elliptic curve point P , or “invalid”.
  Actions: Convert M to an elliptic curve point P as follows:

    1. If M = 0016 , output P = O.

    2. If M has length d(log2 q)/8e + 1 octets, proceed as follows:

          2.1. Parse M = Y k X as a single octet Y followed by d(log2 q)/8e octets X.
          2.2. Convert X to a field element xP of Fq using the conversion routine specified in Sec-
               tion 2.3.6. Output “invalid” and stop if the routine outputs “invalid”.
          2.3. If Y = 0216 , set ỹP = 0, and if Y = 0316 , set ỹP = 1. Otherwise output “invalid” and
               stop.
          2.4. Derive from xP and ỹP an elliptic curve point P = (xP , yP ), where:
            2.4.1. If q = p is an odd prime, compute the field element α ≡ x3P + axP + b (mod p), and
                   compute a square root β of α modulo p. Output “invalid” and stop if there are
                   no square roots of α modulo p, otherwise set yP = β if β ≡ ỹP (mod 2), and set
                   yP = p − β if β 6≡ ỹP (mod 2).
                                                        m−1
            2.4.2. If q = 2m and xP = 0, output yP = b2      in F2m .

  §2 Mathematical Foundations                                                              Page 11 of 138
  2.3 Data Types and Conversions                                                              SEC 1 Ver. 2.0

            2.4.3. If q = 2m and xP 6= 0, compute the field element β = xP + a + bx−2      P in F2m , and
                                              m−1                                2
                   find an element z = zm−1 x     + · · · + z1 x + z0 such that z + z = β in F2m . Output
                   “invalid” and stop if no such z exists, otherwise set yP = xP z in F2m if z0 = ỹP ,
                   and set yP = xP (z + 1) in F2m if z0 6= ỹP .
          2.5. Output P = (xP , yP ).

     3. If M has length 2d(log2 q)/8e + 1 octets, proceed as follows:

          3.1. Parse M = W k X k Y as a single octet W followed by d(log2 q)/8e octets X followed by
               d(log2 q)/8e octets Y .
          3.2. Check that W = 0416 . If W 6= 0416 , output “invalid” and stop.
          3.3. Convert X to a field element xP of Fq using the conversion routine specified in Sec-
               tion 2.3.6. Output “invalid” and stop if the routine outputs “invalid”.
          3.4. Convert Y to a field element yP of Fq using the conversion routine specified in Sec-
               tion 2.3.6. Output “invalid” and stop if the routine outputs “invalid”.
          3.5. Check that P = (xP , yP ) satisfies the defining equation of the elliptic curve.
          3.6. Output P = (xP , yP ).

SEC 1 3.2.2.1:
  3.2.2.1   Elliptic Curve Public Key Validation Primitive
  The elliptic curve public key validation primitive should be used to check that an elliptic curve
  public key is valid as follows:
  Input: Valid elliptic curve domain parameters T = (p, a, b, G, n, h) or (m, f (x), a, b, G, n, h), and
  an elliptic curve public key Q = (xQ , yQ ) associated with T .
  Output: An indication of whether the elliptic curve public key is valid or not — either “valid” or
  “invalid”.
  Actions: Validate the elliptic curve public key as follows:

    1. Check that Q 6= O.

    2. If T represents elliptic curve domain parameters over Fp , check that xQ and yQ are integers
       in the interval [0, p − 1], and that:
                                         2
                                        yQ ≡ x3Q + axQ + b    (mod p).

    3. If T represents elliptic curve domain parameters over F2m , check that xQ and yQ are binary
       polynomials of degree at most m − 1, and that:
                                      2
                                     yQ + xQ yQ = x3Q + ax2Q + b in F2m .

    4. Check that nQ = O.

    5. If any of the checks fail, output “invalid”, otherwise output “valid”.

  Page 24 of 138                                                      §3 Cryptographic Components
  SEC 1 Ver. 2.0                                                           3.2 Elliptic Curve Key Pairs

  In the routine above, Steps 1, 2, and 3 check that Q is a point on E other than the point at infinity,
  and Step 4 checks that Q is a scalar multiple of G.
  In Step 4, it may not be necessary to compute the point nQ. For example, if h = 1, then nQ = O
  is implied by the checks in Steps 2 and 3, because this property holds for all points Q ∈ E. If
  h = 2 and T represents elliptic curve domain parameters over F2m , then it suffices to check that
  the trace of xQ is 1. Similar checks may be performed in other situations where h is small.
-/

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
     least significant bits of the first byte and the most significant bit
     of the last to zero, set the second most significant bit of the last
     byte to 1 and, finally, decode as little-endian.  This means that the
     resulting integer is of the form 2^254 plus eight times a value
     between 0 and 2^251 - 1 (inclusive).  Likewise, for X448, set the two
     least significant bits of the first byte to 0, and the most
     significant bit of the last byte to 1.  This means that the resulting
     integer is of the form 2^447 plus four times a value between 0 and
     2^445 - 1 (inclusive).

     <CODE BEGINS>
     def decodeScalar25519(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 248
         k_list[31] &= 127
         k_list[31] |= 64
         return decodeLittleEndian(k_list, 255)

     def decodeScalar448(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 252
         k_list[55] |= 128
         return decodeLittleEndian(k_list, 448)
     <CODE ENDS>

     To implement the X25519(k, u) and X448(k, u) functions (where k is
     the scalar and u is the u-coordinate), first decode k and u and then
     perform the following procedure, which is taken from [curve25519] and
     based on formulas from [montgomery].  All calculations are performed
     in GF(p), i.e., they are performed modulo p.  The constant a24 is
     (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4
     = 39081 for curve448/X448.

     x_1 = u
     x_2 = 1
     z_2 = 0
     x_3 = u
     z_3 = 1
     swap = 0

     For t = bits-1 down to 0:
         k_t = (k >> t) & 1
         swap ^= k_t
         // Conditional swap; see text below.
         (x_2, x_3) = cswap(swap, x_2, x_3)
         (z_2, z_3) = cswap(swap, z_2, z_3)
         swap = k_t

         A = x_2 + z_2
         AA = A^2
         B = x_2 - z_2
         BB = B^2
         E = AA - BB
         C = x_3 + z_3
         D = x_3 - z_3
         DA = D * A
         CB = C * B
         x_3 = (DA + CB)^2
         z_3 = x_1 * (DA - CB)^2
         x_2 = AA * BB
         z_2 = E * (AA + a24 * E)

     // Conditional swap; see text below.
     (x_2, x_3) = cswap(swap, x_2, x_3)
     (z_2, z_3) = cswap(swap, z_2, z_3)
     Return x_2 * (z_2^(p - 2))

     (Note that these formulas are slightly different from Montgomery's
     original paper.  Implementations are free to use any correct
     formulas.)

     Finally, encode the resulting value as 32 or 56 bytes in little-
     endian order.  For X25519, the unused, most significant bit MUST be
     zero.

     The cswap function SHOULD be implemented in constant time (i.e.,
     independent of the swap argument).  For example, this can be done as
     follows:

     cswap(swap, x_2, x_3):
           dummy = mask(swap) AND (x_2 XOR x_3)
           x_2 = x_2 XOR dummy
           x_3 = x_3 XOR dummy
           Return (x_2, x_3)

     Where mask(swap) is the all-1 or all-0 word of the same length as x_2
     and x_3, computed, e.g., as mask(swap) = 0 - swap.
-/

/- RFC text (verbatim):
RFC 7748 4.2:
  4.2.  Curve448

     For the ~224-bit security level, the prime 2^448 - 2^224 - 1 is
     recommended for performance on a wide range of architectures.  This
     prime is congruent to 3 mod 4, and the derivation procedure in
     Appendix A results in the following Montgomery curve, called
     "curve448":

     p  2^448 - 2^224 - 1

     A  156326

     order  2^446 -
        0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d

     cofactor  4

     U(P)  5

     V(P)  355293926785568175264127502063783334808976399387714271831880898
        435169088786967410002932673765864550910142774147268105838985595290
        606362

     This curve is birationally equivalent to the Edwards curve x^2 + y^2
     = 1 + d*x^2*y^2 where:

     p  2^448 - 2^224 - 1

     d  611975850744529176160423220965553317543219696871016626328968936415
        087860042636474891785599283666020414768678979989378147065462815545
        017

     order  2^446 -
        0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d

     cofactor  4

     X(P)  345397493039729516374008604150537410266655260075183290216406970
        281645695073672344430481787759340633221708391583424041788924124567
        700732

     Y(P)  363419362147803445274661903944002267176820680343659030140745099
        590306164083365386343198191849338272965044442230921818680526749009
        182718

     The birational maps are:

       (u, v) = ((y-1)/(y+1), sqrt(156324)*u/x)
       (x, y) = (sqrt(156324)*u/v, (1+u)/(1-u))

     Both of those curves are also 4-isogenous to the following Edwards
     curve x^2 + y^2 = 1 + d*x^2*y^2, called "edwards448", where:

     p  2^448 - 2^224 - 1

     d  -39081

     order  2^446 -
        0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d

     cofactor  4

     X(P)  224580040295924300187604334099896036246789641632564134246125461
        686950415467406032909029192869357953282578032075146446173674602635
        247710

     Y(P)  298819210078481492676017930443930673437544040154080242095928241
        372331506189835876003536878655418784733982303233503462500531545062
        832660

     The 4-isogeny maps between the Montgomery curve and this Edwards
     curve are:

       (u, v) = (y^2/x^2, (2 - x^2 - y^2)*y/x^3)
       (x, y) = (4*v*(u^2 - 1)/(u^4 - 2*u^2 + 4*v^2 + 1),
                 -(u^5 - 2*u^3 - 4*u*v^2 + u)/
                 (u^5 - 2*u^2*v^2 - 2*u^3 - 2*v^2 + u))

     The curve edwards448 defined here is also called "Goldilocks" and is
     equal to the one defined in [goldilocks].
-/

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
-/

