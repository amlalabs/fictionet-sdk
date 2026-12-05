import Tls.Spec.NamedGroups
import Tls.Spec.Presentation

section
namespace Tls

/-! ## §4.2.8.1, §4.2.8.2 Key share values -/

/- RFC text (verbatim):
RFC 5903 3.1:
  IKE and IKEv2 implementations SHOULD support an ECP group with the
  following characteristics.  The curve is based on the integers modulo
  the generalized Mersenne prime p given by:

RFC 5903 3.1:
  p = 2^(256)-2^(224)+2^(192)+2^(96)-1

RFC 5903 3.1:
  Group Prime/Irreducible Polynomial:
   FFFFFFFF 00000001 00000000 00000000 00000000 FFFFFFFF FFFFFFFF FFFFFFFF
-/
/-- RFC 5903 §3.1 P-256 prime. -/
def p256P : Nat := 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
/- RFC text (verbatim):
RFC 5903 3.1:
  The equation for the elliptic curve is:

RFC 5903 3.1:
  y^2 = x^3 - 3 x + b

RFC 5903 3.1:
  Group Curve b:
   5AC635D8 AA3A93E7 B3EBBD55 769886BC 651D06B0 CC53B0F6 3BCE3C3E 27D2604B
-/
/-- RFC 5903 §3.1 P-256 curve b. -/
def p256B : Nat := 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
/- RFC text (verbatim):
RFC 5903 3.2:
  IKE and IKEv2 implementations SHOULD support an ECP group with the
  following characteristics.  The curve is based on the integers modulo
  the generalized Mersenne prime p given by:

RFC 5903 3.2:
  p = 2^(384)-2^(128)-2^(96)+2^(32)-1

RFC 5903 3.2:
  Group Prime/Irreducible Polynomial:
   FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFE
   FFFFFFFF 00000000 00000000 FFFFFFFF
-/
/-- RFC 5903 §3.2 P-384 prime. -/
def p384P : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFF0000000000000000FFFFFFFF
/- RFC text (verbatim):
RFC 5903 3.2:
  The equation for the elliptic curve is:

RFC 5903 3.2:
  y^2 = x^3 - 3 x + b

RFC 5903 3.2:
  Group Curve b:
   B3312FA7 E23EE7E4 988E056B E3F82D19 181D9C6E FE814112 0314088F 5013875A
   C656398D 8A2ED19D 2A85C8ED D3EC2AEF
-/
/-- RFC 5903 §3.2 P-384 curve b. -/
def p384B : Nat :=
  0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF
/- RFC text (verbatim):
RFC 5903 3.3:
  IKE and IKEv2 implementations SHOULD support an ECP group with the
  following characteristics.  The curve is based on the integers modulo
  the Mersenne prime p given by:

RFC 5903 3.3:
  p = 2^(521)-1

RFC 5903 3.3:
  Group Prime/Irreducible Polynomial:
   01FFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
   FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
   FFFF
-/
/-- RFC 5903 §3.3 P-521 prime. -/
def p521P : Nat := 2 ^ 521 - 1
/- RFC text (verbatim):
RFC 5903 3.3:
  The equation for the elliptic curve is:

RFC 5903 3.3:
  y^2 = x^3 - 3 x + b

RFC 5903 3.3:
  Group Curve b:
   0051953E B9618E1C 9A1F929A 21A0B685 40EEA2DA 725B99B3 15F3B8B4 89918EF1
   09E15619 3951EC7E 937B1652 C0BD3BB1 BF073573 DF883D2C 34F1EF45 1FD46B50
   3F00
-/
/-- RFC 5903 §3.3 P-521 curve b. -/
def p521B : Nat :=
  0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

/- RFC text (verbatim):
RFC 8446 4.2.8.2:
  For the curves secp256r1, secp384r1, and secp521r1, peers MUST
  validate each other's public value Q by ensuring that the point is a
  valid point on the elliptic curve.  The appropriate validation
  procedures are defined in Section 4.3.7 of [ECDSA] and alternatively
  in Section 5.6.2.3 of [KEYAGREEMENT].  This process consists of three
  steps: (1) verify that Q is not the point at infinity (O), (2) verify
  that for Q = (x, y) both integers x and y are in the correct
  interval, and (3) ensure that (x, y) is a correct solution to the
  elliptic curve equation.  For these curves, implementors do not need
  to verify membership in the correct subgroup.

RFC 5903 3.1:
  The equation for the elliptic curve is:

RFC 5903 3.1:
  y^2 = x^3 - 3 x + b
-/
/-- §4.2.8.2: a valid P-curve public value: "(1) verify that Q is not the
point at infinity (O), (2) verify that for Q = (x, y) both integers x and y
are in the correct interval, and (3) ensure that (x, y) is a correct
solution to the elliptic curve equation" (RFC 8446 §4.2.8.2), the equation
being `y^2 = x^3 - 3x + b` (RFC 5903 §3).
The uncompressed form cannot encode the point at infinity, so (1) holds of
every decoded point. -/
def OnCurve (p b x y : Nat) : Prop :=
  x < p ∧ y < p ∧ (y * y) % p = (x * x * x + 3 * (p - 1) * x + b) % p

/- RFC text (verbatim):
RFC 8446 4.2.8.2:
  For secp256r1, secp384r1, and secp521r1, the contents are the
  serialized value of the following struct:

RFC 8446 4.2.8.2:
  struct {
      uint8 legacy_form = 4;
      opaque X[coordinate_length];
      opaque Y[coordinate_length];
  } UncompressedPointRepresentation;

RFC 8446 4.2.8.2:
  X and Y, respectively, are the binary representations of the x and y
  values in network byte order.  There are no internal length markers,
  so each number representation occupies as many octets as implied by
  the curve parameters.  For P-256, this means that each of X and Y use
  32 octets, padded on the left by zeros if necessary.  For P-384, they
  take 48 octets each.  For P-521, they take 66 octets each.

RFC 8446 4.2.8.2:
  Note: Versions of TLS prior to 1.3 permitted point format
  negotiation; TLS 1.3 removes this feature in favor of a single point
  format for each curve.
-/
/-- §4.2.8.2 `UncompressedPointRepresentation`: `uint8 legacy_form = 4;
opaque X[coordinate_length]; opaque Y[coordinate_length]`, with each
coordinate "padded on the left by zeros if necessary". -/
def UncompressedPoint (coord p b : Nat) (k : Bytes) : Prop :=
  k.length = 1 + 2 * coord ∧ k.head? = some 4 ∧
  OnCurve p b (beNat ((k.drop 1).take coord)) (beNat (k.drop (1 + coord)))

/- RFC text (verbatim):
RFC 7919 Appendix A.1:
  The hexadecimal representation of p is:

   FFFFFFFF FFFFFFFF ADF85458 A2BB4A9A AFDC5620 273D3CF1
   D8B9C583 CE2D3695 A9E13641 146433FB CC939DCE 249B3EF9
   7D2FE363 630C75D8 F681B202 AEC4617A D3DF1ED5 D5FD6561
   2433F51F 5F066ED0 85636555 3DED1AF3 B557135E 7F57C935
   984F0C70 E0E68B77 E2A689DA F3EFE872 1DF158A1 36ADE735
   30ACCA4F 483A797A BC0AB182 B324FB61 D108A94B B2C8E3FB
   B96ADAB7 60D7F468 1D4F42A3 DE394DF4 AE56EDE7 6372BB19
   0B07A7C8 EE0A6D70 9E02FCE1 CDF7E2EC C03404CD 28342F61
   9172FE9C E98583FF 8E4F1232 EEF28183 C3FE3B1B 4C6FAD73
   3BB5FCBC 2EC22005 C58EF183 7D1683B2 C6F34A26 C1B2EFFA
   886B4238 61285C97 FFFFFFFF FFFFFFFF
-/
/-- RFC 7919 Appendix A: the prime p of ffdhe2048. -/
def ffdhe2048P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B423861285C97FFFFFFFFFFFFFFFF
/- RFC text (verbatim):
RFC 7919 Appendix A.2:
  The hexadecimal representation of p is:

   FFFFFFFF FFFFFFFF ADF85458 A2BB4A9A AFDC5620 273D3CF1
   D8B9C583 CE2D3695 A9E13641 146433FB CC939DCE 249B3EF9
   7D2FE363 630C75D8 F681B202 AEC4617A D3DF1ED5 D5FD6561
   2433F51F 5F066ED0 85636555 3DED1AF3 B557135E 7F57C935
   984F0C70 E0E68B77 E2A689DA F3EFE872 1DF158A1 36ADE735
   30ACCA4F 483A797A BC0AB182 B324FB61 D108A94B B2C8E3FB
   B96ADAB7 60D7F468 1D4F42A3 DE394DF4 AE56EDE7 6372BB19
   0B07A7C8 EE0A6D70 9E02FCE1 CDF7E2EC C03404CD 28342F61
   9172FE9C E98583FF 8E4F1232 EEF28183 C3FE3B1B 4C6FAD73
   3BB5FCBC 2EC22005 C58EF183 7D1683B2 C6F34A26 C1B2EFFA
   886B4238 611FCFDC DE355B3B 6519035B BC34F4DE F99C0238
   61B46FC9 D6E6C907 7AD91D26 91F7F7EE 598CB0FA C186D91C
   AEFE1309 85139270 B4130C93 BC437944 F4FD4452 E2D74DD3
   64F2E21E 71F54BFF 5CAE82AB 9C9DF69E E86D2BC5 22363A0D
   ABC52197 9B0DEADA 1DBF9A42 D5C4484E 0ABCD06B FA53DDEF
   3C1B20EE 3FD59D7C 25E41D2B 66C62E37 FFFFFFFF FFFFFFFF
-/
/-- RFC 7919 Appendix A: the prime p of ffdhe3072. -/
def ffdhe3072P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B66C62E37FFFFFFFFFFFFFFFF
/- RFC text (verbatim):
RFC 7919 Appendix A.3:
  The hexadecimal representation of p is:

   FFFFFFFF FFFFFFFF ADF85458 A2BB4A9A AFDC5620 273D3CF1
   D8B9C583 CE2D3695 A9E13641 146433FB CC939DCE 249B3EF9
   7D2FE363 630C75D8 F681B202 AEC4617A D3DF1ED5 D5FD6561
   2433F51F 5F066ED0 85636555 3DED1AF3 B557135E 7F57C935
   984F0C70 E0E68B77 E2A689DA F3EFE872 1DF158A1 36ADE735
   30ACCA4F 483A797A BC0AB182 B324FB61 D108A94B B2C8E3FB
   B96ADAB7 60D7F468 1D4F42A3 DE394DF4 AE56EDE7 6372BB19
   0B07A7C8 EE0A6D70 9E02FCE1 CDF7E2EC C03404CD 28342F61
   9172FE9C E98583FF 8E4F1232 EEF28183 C3FE3B1B 4C6FAD73
   3BB5FCBC 2EC22005 C58EF183 7D1683B2 C6F34A26 C1B2EFFA
   886B4238 611FCFDC DE355B3B 6519035B BC34F4DE F99C0238
   61B46FC9 D6E6C907 7AD91D26 91F7F7EE 598CB0FA C186D91C
   AEFE1309 85139270 B4130C93 BC437944 F4FD4452 E2D74DD3
   64F2E21E 71F54BFF 5CAE82AB 9C9DF69E E86D2BC5 22363A0D
   ABC52197 9B0DEADA 1DBF9A42 D5C4484E 0ABCD06B FA53DDEF
   3C1B20EE 3FD59D7C 25E41D2B 669E1EF1 6E6F52C3 164DF4FB
   7930E9E4 E58857B6 AC7D5F42 D69F6D18 7763CF1D 55034004
   87F55BA5 7E31CC7A 7135C886 EFB4318A ED6A1E01 2D9E6832
   A907600A 918130C4 6DC778F9 71AD0038 092999A3 33CB8B7A
   1A1DB93D 7140003C 2A4ECEA9 F98D0ACC 0A8291CD CEC97DCF
   8EC9B55A 7F88A46B 4DB5A851 F44182E1 C68A007E 5E655F6A
   FFFFFFFF FFFFFFFF
-/
/-- RFC 7919 Appendix A: the prime p of ffdhe4096. -/
def ffdhe4096P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B669E1EF16E6F52C3164DF4FB7930E9E4E58857B6AC7D5F42D69F6D187763CF1D5503400487F55BA57E31CC7A7135C886EFB4318AED6A1E012D9E6832A907600A918130C46DC778F971AD0038092999A333CB8B7A1A1DB93D7140003C2A4ECEA9F98D0ACC0A8291CDCEC97DCF8EC9B55A7F88A46B4DB5A851F44182E1C68A007E5E655F6AFFFFFFFFFFFFFFFF
/- RFC text (verbatim):
RFC 7919 Appendix A.4:
  The hexadecimal representation of p is:

   FFFFFFFF FFFFFFFF ADF85458 A2BB4A9A AFDC5620 273D3CF1
   D8B9C583 CE2D3695 A9E13641 146433FB CC939DCE 249B3EF9
   7D2FE363 630C75D8 F681B202 AEC4617A D3DF1ED5 D5FD6561
   2433F51F 5F066ED0 85636555 3DED1AF3 B557135E 7F57C935
   984F0C70 E0E68B77 E2A689DA F3EFE872 1DF158A1 36ADE735
   30ACCA4F 483A797A BC0AB182 B324FB61 D108A94B B2C8E3FB
   B96ADAB7 60D7F468 1D4F42A3 DE394DF4 AE56EDE7 6372BB19
   0B07A7C8 EE0A6D70 9E02FCE1 CDF7E2EC C03404CD 28342F61
   9172FE9C E98583FF 8E4F1232 EEF28183 C3FE3B1B 4C6FAD73
   3BB5FCBC 2EC22005 C58EF183 7D1683B2 C6F34A26 C1B2EFFA
   886B4238 611FCFDC DE355B3B 6519035B BC34F4DE F99C0238
   61B46FC9 D6E6C907 7AD91D26 91F7F7EE 598CB0FA C186D91C
   AEFE1309 85139270 B4130C93 BC437944 F4FD4452 E2D74DD3
   64F2E21E 71F54BFF 5CAE82AB 9C9DF69E E86D2BC5 22363A0D
   ABC52197 9B0DEADA 1DBF9A42 D5C4484E 0ABCD06B FA53DDEF
   3C1B20EE 3FD59D7C 25E41D2B 669E1EF1 6E6F52C3 164DF4FB
   7930E9E4 E58857B6 AC7D5F42 D69F6D18 7763CF1D 55034004
   87F55BA5 7E31CC7A 7135C886 EFB4318A ED6A1E01 2D9E6832
   A907600A 918130C4 6DC778F9 71AD0038 092999A3 33CB8B7A
   1A1DB93D 7140003C 2A4ECEA9 F98D0ACC 0A8291CD CEC97DCF
   8EC9B55A 7F88A46B 4DB5A851 F44182E1 C68A007E 5E0DD902
   0BFD64B6 45036C7A 4E677D2C 38532A3A 23BA4442 CAF53EA6
   3BB45432 9B7624C8 917BDD64 B1C0FD4C B38E8C33 4C701C3A
   CDAD0657 FCCFEC71 9B1F5C3E 4E46041F 388147FB 4CFDB477
   A52471F7 A9A96910 B855322E DB6340D8 A00EF092 350511E3
   0ABEC1FF F9E3A26E 7FB29F8C 183023C3 587E38DA 0077D9B4
   763E4E4B 94B2BBC1 94C6651E 77CAF992 EEAAC023 2A281BF6
   B3A739C1 22611682 0AE8DB58 47A67CBE F9C9091B 462D538C
   D72B0374 6AE77F5E 62292C31 1562A846 505DC82D B854338A
   E49F5235 C95B9117 8CCF2DD5 CACEF403 EC9D1810 C6272B04
   5B3B71F9 DC6B80D6 3FDD4A8E 9ADB1E69 62A69526 D43161C1
   A41D570D 7938DAD4 A40E329C D0E40E65 FFFFFFFF FFFFFFFF
-/
/-- RFC 7919 Appendix A: the prime p of ffdhe6144. -/
def ffdhe6144P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B669E1EF16E6F52C3164DF4FB7930E9E4E58857B6AC7D5F42D69F6D187763CF1D5503400487F55BA57E31CC7A7135C886EFB4318AED6A1E012D9E6832A907600A918130C46DC778F971AD0038092999A333CB8B7A1A1DB93D7140003C2A4ECEA9F98D0ACC0A8291CDCEC97DCF8EC9B55A7F88A46B4DB5A851F44182E1C68A007E5E0DD9020BFD64B645036C7A4E677D2C38532A3A23BA4442CAF53EA63BB454329B7624C8917BDD64B1C0FD4CB38E8C334C701C3ACDAD0657FCCFEC719B1F5C3E4E46041F388147FB4CFDB477A52471F7A9A96910B855322EDB6340D8A00EF092350511E30ABEC1FFF9E3A26E7FB29F8C183023C3587E38DA0077D9B4763E4E4B94B2BBC194C6651E77CAF992EEAAC0232A281BF6B3A739C1226116820AE8DB5847A67CBEF9C9091B462D538CD72B03746AE77F5E62292C311562A846505DC82DB854338AE49F5235C95B91178CCF2DD5CACEF403EC9D1810C6272B045B3B71F9DC6B80D63FDD4A8E9ADB1E6962A69526D43161C1A41D570D7938DAD4A40E329CD0E40E65FFFFFFFFFFFFFFFF
/- RFC text (verbatim):
RFC 7919 Appendix A.5:
  The hexadecimal representation of p is:

   FFFFFFFF FFFFFFFF ADF85458 A2BB4A9A AFDC5620 273D3CF1
   D8B9C583 CE2D3695 A9E13641 146433FB CC939DCE 249B3EF9
   7D2FE363 630C75D8 F681B202 AEC4617A D3DF1ED5 D5FD6561
   2433F51F 5F066ED0 85636555 3DED1AF3 B557135E 7F57C935
   984F0C70 E0E68B77 E2A689DA F3EFE872 1DF158A1 36ADE735
   30ACCA4F 483A797A BC0AB182 B324FB61 D108A94B B2C8E3FB
   B96ADAB7 60D7F468 1D4F42A3 DE394DF4 AE56EDE7 6372BB19
   0B07A7C8 EE0A6D70 9E02FCE1 CDF7E2EC C03404CD 28342F61
   9172FE9C E98583FF 8E4F1232 EEF28183 C3FE3B1B 4C6FAD73
   3BB5FCBC 2EC22005 C58EF183 7D1683B2 C6F34A26 C1B2EFFA
   886B4238 611FCFDC DE355B3B 6519035B BC34F4DE F99C0238
   61B46FC9 D6E6C907 7AD91D26 91F7F7EE 598CB0FA C186D91C
   AEFE1309 85139270 B4130C93 BC437944 F4FD4452 E2D74DD3
   64F2E21E 71F54BFF 5CAE82AB 9C9DF69E E86D2BC5 22363A0D
   ABC52197 9B0DEADA 1DBF9A42 D5C4484E 0ABCD06B FA53DDEF
   3C1B20EE 3FD59D7C 25E41D2B 669E1EF1 6E6F52C3 164DF4FB
   7930E9E4 E58857B6 AC7D5F42 D69F6D18 7763CF1D 55034004
   87F55BA5 7E31CC7A 7135C886 EFB4318A ED6A1E01 2D9E6832
   A907600A 918130C4 6DC778F9 71AD0038 092999A3 33CB8B7A
   1A1DB93D 7140003C 2A4ECEA9 F98D0ACC 0A8291CD CEC97DCF
   8EC9B55A 7F88A46B 4DB5A851 F44182E1 C68A007E 5E0DD902
   0BFD64B6 45036C7A 4E677D2C 38532A3A 23BA4442 CAF53EA6
   3BB45432 9B7624C8 917BDD64 B1C0FD4C B38E8C33 4C701C3A
   CDAD0657 FCCFEC71 9B1F5C3E 4E46041F 388147FB 4CFDB477
   A52471F7 A9A96910 B855322E DB6340D8 A00EF092 350511E3
   0ABEC1FF F9E3A26E 7FB29F8C 183023C3 587E38DA 0077D9B4
   763E4E4B 94B2BBC1 94C6651E 77CAF992 EEAAC023 2A281BF6
   B3A739C1 22611682 0AE8DB58 47A67CBE F9C9091B 462D538C
   D72B0374 6AE77F5E 62292C31 1562A846 505DC82D B854338A
   E49F5235 C95B9117 8CCF2DD5 CACEF403 EC9D1810 C6272B04
   5B3B71F9 DC6B80D6 3FDD4A8E 9ADB1E69 62A69526 D43161C1
   A41D570D 7938DAD4 A40E329C CFF46AAA 36AD004C F600C838
   1E425A31 D951AE64 FDB23FCE C9509D43 687FEB69 EDD1CC5E
   0B8CC3BD F64B10EF 86B63142 A3AB8829 555B2F74 7C932665
   CB2C0F1C C01BD702 29388839 D2AF05E4 54504AC7 8B758282
   2846C0BA 35C35F5C 59160CC0 46FD8251 541FC68C 9C86B022
   BB709987 6A460E74 51A8A931 09703FEE 1C217E6C 3826E52C
   51AA691E 0E423CFC 99E9E316 50C1217B 624816CD AD9A95F9
   D5B80194 88D9C0A0 A1FE3075 A577E231 83F81D4A 3F2FA457
   1EFC8CE0 BA8A4FE8 B6855DFE 72B0A66E DED2FBAB FBE58A30
   FAFABE1C 5D71A87E 2F741EF8 C1FE86FE A6BBFDE5 30677F0D
   97D11D49 F7A8443D 0822E506 A9F4614E 011E2A94 838FF88C
   D68C8BB7 C5C6424C FFFFFFFF FFFFFFFF
-/
/-- RFC 7919 Appendix A: the prime p of ffdhe8192. -/
def ffdhe8192P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B669E1EF16E6F52C3164DF4FB7930E9E4E58857B6AC7D5F42D69F6D187763CF1D5503400487F55BA57E31CC7A7135C886EFB4318AED6A1E012D9E6832A907600A918130C46DC778F971AD0038092999A333CB8B7A1A1DB93D7140003C2A4ECEA9F98D0ACC0A8291CDCEC97DCF8EC9B55A7F88A46B4DB5A851F44182E1C68A007E5E0DD9020BFD64B645036C7A4E677D2C38532A3A23BA4442CAF53EA63BB454329B7624C8917BDD64B1C0FD4CB38E8C334C701C3ACDAD0657FCCFEC719B1F5C3E4E46041F388147FB4CFDB477A52471F7A9A96910B855322EDB6340D8A00EF092350511E30ABEC1FFF9E3A26E7FB29F8C183023C3587E38DA0077D9B4763E4E4B94B2BBC194C6651E77CAF992EEAAC0232A281BF6B3A739C1226116820AE8DB5847A67CBEF9C9091B462D538CD72B03746AE77F5E62292C311562A846505DC82DB854338AE49F5235C95B91178CCF2DD5CACEF403EC9D1810C6272B045B3B71F9DC6B80D63FDD4A8E9ADB1E6962A69526D43161C1A41D570D7938DAD4A40E329CCFF46AAA36AD004CF600C8381E425A31D951AE64FDB23FCEC9509D43687FEB69EDD1CC5E0B8CC3BDF64B10EF86B63142A3AB8829555B2F747C932665CB2C0F1CC01BD70229388839D2AF05E454504AC78B7582822846C0BA35C35F5C59160CC046FD8251541FC68C9C86B022BB7099876A460E7451A8A93109703FEE1C217E6C3826E52C51AA691E0E423CFC99E9E31650C1217B624816CDAD9A95F9D5B8019488D9C0A0A1FE3075A577E23183F81D4A3F2FA4571EFC8CE0BA8A4FE8B6855DFE72B0A66EDED2FBABFBE58A30FAFABE1C5D71A87E2F741EF8C1FE86FEA6BBFDE530677F0D97D11D49F7A8443D0822E506A9F4614E011E2A94838FF88CD68C8BB7C5C6424CFFFFFFFFFFFFFFFF

/- RFC text (verbatim):
RFC 8446 4.2.8.1:
  Diffie-Hellman [DH76] parameters for both clients and servers are
  encoded in the opaque key_exchange field of a KeyShareEntry in a
  KeyShare structure.  The opaque value contains the Diffie-Hellman
  public value (Y = g^X mod p) for the specified group (see [RFC7919]
  for group definitions) encoded as a big-endian integer and padded to
  the left with zeros to the size of p in bytes.

RFC 8446 4.2.8.1:
  Note: For a given Diffie-Hellman group, the padding results in all
  public keys having the same length.

RFC 8446 4.2.8.1:
  Peers MUST validate each other's public key Y by ensuring that 1 < Y
  < p-1.  This check ensures that the remote peer is properly behaved
  and isn't forcing the local system into a small subgroup.
-/
/-- §4.2.8.1: a finite field share is "the Diffie-Hellman public value
(Y = g^X mod p) ... encoded as a big-endian integer and padded to the left
with zeros to the size of p in bytes", and "Peers MUST validate each
other's public key Y by ensuring that 1 < Y < p-1". -/
def FfdheShare (p : Nat) (k : Bytes) : Prop :=
  k.length = (Nat.log2 p + 8) / 8 ∧ 1 < beNat k ∧ beNat k < p - 1

/- RFC text (verbatim):
RFC 8446 4.2.8.1:
  Diffie-Hellman [DH76] parameters for both clients and servers are
  encoded in the opaque key_exchange field of a KeyShareEntry in a
  KeyShare structure.  The opaque value contains the Diffie-Hellman
  public value (Y = g^X mod p) for the specified group (see [RFC7919]
  for group definitions) encoded as a big-endian integer and padded to
  the left with zeros to the size of p in bytes.

RFC 8446 4.2.8.1:
  Note: For a given Diffie-Hellman group, the padding results in all
  public keys having the same length.

RFC 8446 4.2.8.1:
  Peers MUST validate each other's public key Y by ensuring that 1 < Y
  < p-1.  This check ensures that the remote peer is properly behaved
  and isn't forcing the local system into a small subgroup.

RFC 8446 4.2.8.2:
  For secp256r1, secp384r1, and secp521r1, the contents are the
  serialized value of the following struct:

RFC 8446 4.2.8.2:
  X and Y, respectively, are the binary representations of the x and y
  values in network byte order.  There are no internal length markers,
  so each number representation occupies as many octets as implied by
  the curve parameters.  For P-256, this means that each of X and Y use
  32 octets, padded on the left by zeros if necessary.  For P-384, they
  take 48 octets each.  For P-521, they take 66 octets each.

RFC 8446 4.2.8.2:
  For the curves secp256r1, secp384r1, and secp521r1, peers MUST
  validate each other's public value Q by ensuring that the point is a
  valid point on the elliptic curve.  The appropriate validation
  procedures are defined in Section 4.3.7 of [ECDSA] and alternatively
  in Section 5.6.2.3 of [KEYAGREEMENT].  This process consists of three
  steps: (1) verify that Q is not the point at infinity (O), (2) verify
  that for Q = (x, y) both integers x and y are in the correct
  interval, and (3) ensure that (x, y) is a correct solution to the
  elliptic curve equation.  For these curves, implementors do not need
  to verify membership in the correct subgroup.

RFC 8446 4.2.8.2:
  For X25519 and X448, the contents of the public value are the byte
  string inputs and outputs of the corresponding functions defined in
  [RFC7748]: 32 bytes for X25519 and 56 bytes for X448.

RFC 8446 4.2.8:
  key_exchange:  Key exchange information.  The contents of this field
     are determined by the specified group and its corresponding
     definition.  Finite Field Diffie-Hellman [DH76] parameters are
     described in Section 4.2.8.1; Elliptic Curve Diffie-Hellman
     parameters are described in Section 4.2.8.2.
-/
/-- §4.2.8.1, §4.2.8.2: the key_exchange value is well formed and valid for
its group: P-256/384/521 points of 32/48/66-byte coordinates, X25519 32
bytes and X448 56 bytes ("32 bytes for X25519 and 56 bytes for X448"), and
FFDHE values in range. For groups outside §4.2.7 the RFC states nothing,
and an endpoint never uses a share of a group it does not support. -/
def ShareValid (group : UInt16) (k : Bytes) : Prop :=
  (group = Group.secp256r1 → UncompressedPoint 32 p256P p256B k) ∧
  (group = Group.secp384r1 → UncompressedPoint 48 p384P p384B k) ∧
  (group = Group.secp521r1 → UncompressedPoint 66 p521P p521B k) ∧
  (group = Group.x25519 → k.length = 32) ∧
  (group = Group.x448 → k.length = 56) ∧
  (group = Group.ffdhe2048 → FfdheShare ffdhe2048P k) ∧
  (group = Group.ffdhe3072 → FfdheShare ffdhe3072P k) ∧
  (group = Group.ffdhe4096 → FfdheShare ffdhe4096P k) ∧
  (group = Group.ffdhe6144 → FfdheShare ffdhe6144P k) ∧
  (group = Group.ffdhe8192 → FfdheShare ffdhe8192P k)

/- RFC text (verbatim):
RFC 8446 4.2.8.1:
  Diffie-Hellman [DH76] parameters for both clients and servers are
  encoded in the opaque key_exchange field of a KeyShareEntry in a
  KeyShare structure.  The opaque value contains the Diffie-Hellman
  public value (Y = g^X mod p) for the specified group (see [RFC7919]
  for group definitions) encoded as a big-endian integer and padded to
  the left with zeros to the size of p in bytes.

RFC 8446 4.2.8.1:
  Note: For a given Diffie-Hellman group, the padding results in all
  public keys having the same length.

RFC 8446 4.2.8.2:
  For X25519 and X448, the contents of the public value are the byte
  string inputs and outputs of the corresponding functions defined in
  [RFC7748]: 32 bytes for X25519 and 56 bytes for X448.

RFC 7919 Appendix A.1:
  The generator is: g = 2

RFC 7748 5:
  The u-coordinates are elements of the underlying field GF(2^255 - 19)
  or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
  little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
  256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
  minimal.  When receiving such an array, implementations of X25519
  (but not X448) MUST mask the most significant bit in the final byte.
  This is done to preserve compatibility with point formats that
  reserve the sign bit for use in other protocols and to increase
  resistance to implementation fingerprinting.

RFC 7748 5:
  Implementations MUST accept non-canonical values and process them as
  if they had been reduced modulo the field prime.  The non-canonical
  values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
  - 1 through 2^448 - 1 for X448.

RFC 7748 5:
  Finally, encode the resulting value as 32 or 56 bytes in little-
  endian order.  For X25519, the unused, most significant bit MUST be
  zero.
-/
/-- §4.2.8.1, §4.2.8.2: outgoing finite-field shares are powers of the
group generator (RFC 7919 Appendix A fixes g = 2). X25519 and X448 output
canonical little-endian field elements (RFC 7748 §5). The receiver's
range and encoding checks deliberately remain weaker: it accepts
noncanonical Montgomery inputs and need not test finite-field subgroup
membership. Private-key generation and scalar multiplication are supplied
by the cryptographic primitive implementation. -/
def SentShareValid (group : UInt16) (k : Bytes) : Prop :=
  ShareValid group k ∧
  (group = Group.x25519 → beNat k.reverse < 2 ^ 255 - 19) ∧
  (group = Group.x448 → beNat k.reverse < 2 ^ 448 - 2 ^ 224 - 1) ∧
  (group = Group.ffdhe2048 → ∃ x : Nat, 0 < x ∧ beNat k = 2 ^ x % ffdhe2048P) ∧
  (group = Group.ffdhe3072 → ∃ x : Nat, 0 < x ∧ beNat k = 2 ^ x % ffdhe3072P) ∧
  (group = Group.ffdhe4096 → ∃ x : Nat, 0 < x ∧ beNat k = 2 ^ x % ffdhe4096P) ∧
  (group = Group.ffdhe6144 → ∃ x : Nat, 0 < x ∧ beNat k = 2 ^ x % ffdhe6144P) ∧
  (group = Group.ffdhe8192 → ∃ x : Nat, 0 < x ∧ beNat k = 2 ^ x % ffdhe8192P)

/- RFC text (verbatim):
RFC 8446 7.4.1:
  For finite field groups, a conventional Diffie-Hellman [DH76]
  computation is performed.  The negotiated key (Z) is converted to a
  byte string by encoding in big-endian form and left-padded with zeros
  up to the size of the prime.  This byte string is used as the shared
  secret in the key schedule as specified above.

RFC 8446 7.4.2:
  For secp256r1, secp384r1, and secp521r1, ECDH calculations (including
  parameter and key generation as well as the shared secret
  calculation) are performed according to [IEEE1363] using the
  ECKAS-DH1 scheme with the identity map as the key derivation function
  (KDF), so that the shared secret is the x-coordinate of the ECDH
  shared secret elliptic curve point represented as an octet string.
  Note that this octet string ("Z" in IEEE 1363 terminology) as output
  by FE2OSP (the Field Element to Octet String Conversion Primitive)
  has constant length for any given field; leading zeros found in this
  octet string MUST NOT be truncated.

RFC 8446 7.4.2:
  For secp256r1, secp384r1, and secp521r1, ECDH calculations (including
  parameter and key generation as well as the shared secret
  calculation) are performed according to [IEEE1363] using the
  ECKAS-DH1 scheme with the identity map as the key derivation function
  (KDF), so that the shared secret is the x-coordinate of the ECDH
  shared secret elliptic curve point represented as an octet string.
  Note that this octet string ("Z" in IEEE 1363 terminology) as output
  by FE2OSP (the Field Element to Octet String Conversion Primitive)
  has constant length for any given field; leading zeros found in this
  octet string MUST NOT be truncated.

RFC 8446 7.4.2:
  For X25519 and X448, the ECDH calculations are as follows:

  -  The public key to put into the KeyShareEntry.key_exchange
     structure is the result of applying the ECDH scalar multiplication
     function to the secret key of appropriate length (into scalar
     input) and the standard public basepoint (into u-coordinate point
     input).

  -  The ECDH shared secret is the result of applying the ECDH scalar
     multiplication function to the secret key (into scalar input) and
     the peer's public key (into u-coordinate point input).  The output
     is used raw, with no processing.

RFC 7748 5:
  Finally, encode the resulting value as 32 or 56 bytes in little-
  endian order.  For X25519, the unused, most significant bit MUST be
  zero.

RFC 8446 7.4.2:
  For these curves, implementations SHOULD use the approach specified
  in [RFC7748] to calculate the Diffie-Hellman shared secret.
  Implementations MUST check whether the computed Diffie-Hellman shared
  secret is the all-zero value and abort if so, as described in
  Section 6 of [RFC7748].  If implementors use an alternative
  implementation of these elliptic curves, they SHOULD perform the
  additional checks specified in Section 7 of [RFC7748].
-/
/-- §7.4.1 and §7.4.2: the form of the shared secret a key exchange in
`group` produces. The algorithms themselves are in `CryptoSpec.KeyAgreement`.

RFC 8446 §7.4.1: "For finite field groups, a conventional Diffie-Hellman
[DH76] computation is performed. The negotiated key (Z) is converted to a
byte string by encoding in big-endian form and left-padded with zeros up to
the size of the prime. This byte string is used as the shared secret in the
key schedule as specified above."

RFC 8446 §7.4.2: "Note that this octet string ("Z" in IEEE 1363
terminology) as output by FE2OSP (the Field Element to Octet String
Conversion Primitive) has constant length for any given field; leading
zeros found in this octet string MUST NOT be truncated."

RFC 8446 §7.4.2: "Implementations MUST check whether the computed
Diffie-Hellman shared secret is the all-zero value and abort if so, as
described in Section 6 of [RFC7748]." (For X25519 and X448.)

The lengths are the field sizes: 32, 48 and 66 octets for secp256r1,
secp384r1 and secp521r1 (RFC 5903 §3); 32 and 56 for X25519 and X448
(RFC 7748 §6.1, §6.2); the prime sizes 256 to 1024 for ffdhe2048 to
ffdhe8192 (RFC 7919 Appendix A). -/
def SharedSecretOk (group : UInt16) (secret : Bytes) : Prop :=
  (group = Group.secp256r1 → secret.length = 32) ∧
  (group = Group.secp384r1 → secret.length = 48) ∧
  (group = Group.secp521r1 → secret.length = 66) ∧
  (group = Group.x25519 → secret.length = 32 ∧ secret ≠ List.replicate 32 0) ∧
  (group = Group.x448 → secret.length = 56 ∧ secret ≠ List.replicate 56 0) ∧
  (group = Group.ffdhe2048 → secret.length = 256) ∧
  (group = Group.ffdhe3072 → secret.length = 384) ∧
  (group = Group.ffdhe4096 → secret.length = 512) ∧
  (group = Group.ffdhe6144 → secret.length = 768) ∧
  (group = Group.ffdhe8192 → secret.length = 1024)

end Tls
end
