module

public import CryptoSpec.Ecdsa
public meta import CryptoSpec.Ecdsa
public meta import CryptoSpec.Signature
public meta import CryptoSpec.KeyAgreement
public meta import CryptoSpec.Rsa
public meta import CryptoSpec.Hash

@[expose] public section

/-! # Signature examples, evaluated

RSA and ECDSA checked on published vectors when the file builds:

* RFC 6979 A.2.5 to A.2.7: ECDSA key pairs and signatures on P-256 (SHA-256,
  messages "sample" and "test"), P-384 (SHA-384, "sample") and P-521
  (SHA-512, "sample"), with the per-message k the RFC derives. They check
  public keys, signing with that k, and verification.
* Project Wycheproof (C2SP/wycheproof, testvectors_v1): RSASSA-PSS 2048-bit,
  SHA-256, MGF1-SHA-256, 32-octet salt (rsa_pss_2048_sha256_mgf1_32_test),
  which is rsa_pss_rsae_sha256 of RFC 8446; RSASSA-PKCS1-v1_5 2048-bit with
  SHA-256 signing and verification (rsa_pkcs1_2048_sig_gen_test,
  rsa_signature_2048_sha256_test); ECDSA P-256 with SHA-256 in the r || s
  form (ecdsa_secp256r1_sha256_p1363_test). Each check names its tcId.

Wycheproof publishes no salts for its PSS signatures, so PSS signing is
checked by a round trip: the reference verifier accepts what the reference
signer makes with the Wycheproof PKCS #1 key. -/

namespace CryptoSpec

open Wire

/-! ## RFC 6979 A.2.5 to A.2.7 (ECDSA) -/

def ec6979P256x : Nat := 0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721
def ec6979P256Ux : Nat := 0x60FED4BA255A9D31C961EB74C6356D68C049B8923B61FA6CE669622E60F29FB6
def ec6979P256Uy : Nat := 0x7903FE1008B8BC99A41AE9E95628BC64F2F1B20C2D7E9F5177A3C294D4462299
def ec6979P256SampleK : Nat := 0xA6E3C57DD01ABE90086538398355DD4C3B17AA873382B0F24D6129493D8AAD60
def ec6979P256SampleR : Nat := 0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716
def ec6979P256SampleS : Nat := 0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8
def ec6979P256TestK : Nat := 0xD16B6AE827F17175E040871A1C7EC3500192C4C92677336EC2537ACAEE0008E0
def ec6979P256TestR : Nat := 0xF1ABB023518351CD71D881567B1EA663ED3EFCF6C5132B354F28D3B0B7D38367
def ec6979P256TestS : Nat := 0x019F4113742A2B14BD25926B49C649155F267E60D3814B4C0CC84250E46F0083
def ec6979P384x : Nat := 0x6B9D3DAD2E1B8C1C05B19875B6659F4DE23C3B667BF297BA9AA47740787137D896D5724E4C70A825F872C9EA60D2EDF5
def ec6979P384Ux : Nat := 0xEC3A4E415B4E19A4568618029F427FA5DA9A8BC4AE92E02E06AAE5286B300C64DEF8F0EA9055866064A254515480BC13
def ec6979P384Uy : Nat := 0x8015D9B72D7D57244EA8EF9AC0C621896708A59367F9DFB9F54CA84B3F1C9DB1288B231C3AE0D4FE7344FD2533264720
def ec6979P384SampleK : Nat := 0x94ED910D1A099DAD3254E9242AE85ABDE4BA15168EAF0CA87A555FD56D10FBCA2907E3E83BA95368623B8C4686915CF9
def ec6979P384SampleR : Nat := 0x94EDBB92A5ECB8AAD4736E56C691916B3F88140666CE9FA73D64C4EA95AD133C81A648152E44ACF96E36DD1E80FABE46
def ec6979P384SampleS : Nat := 0x99EF4AEB15F178CEA1FE40DB2603138F130E740A19624526203B6351D0A3A94FA329C145786E679E7B82C71A38628AC8
def ec6979P521x : Nat := 0x0FAD06DAA62BA3B25D2FB40133DA757205DE67F5BB0018FEE8C86E1B68C7E75CAA896EB32F1F47C70855836A6D16FCC1466F6D8FBEC67DB89EC0C08B0E996B83538
def ec6979P521Ux : Nat := 0x1894550D0785932E00EAA23B694F213F8C3121F86DC97A04E5A7167DB4E5BCD371123D46E45DB6B5D5370A7F20FB633155D38FFA16D2BD761DCAC474B9A2F5023A4
def ec6979P521Uy : Nat := 0x0493101C962CD4D2FDDF782285E64584139C2F91B47F87FF82354D6630F746A28A0DB25741B5B34A828008B22ACC23F924FAAFBD4D33F81EA66956DFEAA2BFDFCF5
def ec6979P521SampleK : Nat := 0x1DAE2EA071F8110DC26882D4D5EAE0621A3256FC8847FB9022E2B7D28E6F10198B1574FDD03A9053C08A1854A168AA5A57470EC97DD5CE090124EF52A2F7ECBFFD3
def ec6979P521SampleR : Nat := 0x0C328FAFCBD79DD77850370C46325D987CB525569FB63C5D3BC53950E6D4C5F174E25A1EE9017B5D450606ADD152B534931D7D4E8455CC91F9B15BF05EC36E377FA
def ec6979P521SampleS : Nat := 0x0617CCE7CF5064806C467F678D3B4080D6F1CC50AF26CA209417308281B68AF282623EAA63E5B5C0723D8B8C37FF0777B1A20F8CCB1DCCC43997F1EE0E44DA4A67A

/-- An RFC 6979 example: the public key of x is U, signing the message with
k gives r || s, and that signature verifies. -/
def ecdsa6979Example (c : NistCurve) (h : SignatureHash) (x ux uy : Nat) (msg : String) (k r s : Nat) : Bool :=
  let S := ecdsa c h
  let d := beBytes c.coordLen x
  let q := c.encode (some (ux, uy))
  let sig := beBytes c.orderLen r ++ beBytes c.orderLen s
  S.publicKey d == q &&
  S.sign d (ascii msg) (beBytes c.orderLen k) == some sig &&
  S.verify q (ascii msg) sig

#guard ecdsa6979Example secp256r1 .sha256 ec6979P256x ec6979P256Ux ec6979P256Uy "sample"
  ec6979P256SampleK ec6979P256SampleR ec6979P256SampleS
#guard ecdsa6979Example secp256r1 .sha256 ec6979P256x ec6979P256Ux ec6979P256Uy "test"
  ec6979P256TestK ec6979P256TestR ec6979P256TestS
#guard ecdsa6979Example secp384r1 .sha384 ec6979P384x ec6979P384Ux ec6979P384Uy "sample"
  ec6979P384SampleK ec6979P384SampleR ec6979P384SampleS
#guard ecdsa6979Example secp521r1 .sha512 ec6979P521x ec6979P521Ux ec6979P521Uy "sample"
  ec6979P521SampleK ec6979P521SampleR ec6979P521SampleS

-- The "sample" signature does not verify "test"; nor with s changed by one;
-- nor under another key.
#guard !(ecdsa secp256r1 .sha256).verify (secp256r1.encode (some (ec6979P256Ux, ec6979P256Uy)))
  (ascii "test") (beBytes 32 ec6979P256SampleR ++ beBytes 32 ec6979P256SampleS)
#guard !(ecdsa secp256r1 .sha256).verify (secp256r1.encode (some (ec6979P256Ux, ec6979P256Uy)))
  (ascii "sample") (beBytes 32 ec6979P256SampleR ++ beBytes 32 (ec6979P256SampleS + 1))
#guard !(ecdsa secp256r1 .sha256).verify (secp256r1.encode (some (secp256r1.gx, secp256r1.gy)))
  (ascii "sample") (beBytes 32 ec6979P256SampleR ++ beBytes 32 ec6979P256SampleS)
-- SEC 1 4.1.3: k outside [1, n-1], or of another length, is refused; so is d = 0.
#guard (ecdsa secp256r1 .sha256).sign (beBytes 32 ec6979P256x) (ascii "sample") (beBytes 32 0) == none
#guard (ecdsa secp256r1 .sha256).sign (beBytes 32 ec6979P256x) (ascii "sample") (beBytes 32 secp256r1.n) == none
#guard (ecdsa secp256r1 .sha256).sign (beBytes 32 ec6979P256x) (ascii "sample") (beBytes 31 ec6979P256SampleK) == none
#guard (ecdsa secp256r1 .sha256).sign (beBytes 32 0) (ascii "sample") (beBytes 32 ec6979P256SampleK) == none
-- FIPS 186-4 6.4: a public key off the curve verifies nothing.
#guard !(ecdsa secp256r1 .sha256).verify (secp256r1.encode (some (ec6979P256Ux, ec6979P256Uy + 1)))
  (ascii "sample") (beBytes 32 ec6979P256SampleR ++ beBytes 32 ec6979P256SampleS)

/-! ## Wycheproof vectors -/

-- Wycheproof rsa_pss_2048_sha256_mgf1_32_test.json, group 1
def pssN : Bytes := hex (
  "a2b451a07d0aa5f96e455671513550514a8a5b462ebef717094fa1fee82224e6" ++
  "37f9746d3f7cafd31878d80325b6ef5a1700f65903b469429e89d6eac8845097" ++
  "b5ab393189db92512ed8a7711a1253facd20f79c15e8247f3d3e42e46e48c98e" ++
  "254a2fe9765313a03eff8f17e1a029397a1fa26a8dce26f490ed81299615d981" ++
  "4c22da610428e09c7d9658594266f5c021d0fceca08d945a12be82de4d1ece6b" ++
  "4c03145b5d3495d4ed5411eb878daf05fd7afc3e09ada0f1126422f590975a19" ++
  "69816f48698bcbba1b4d9cae79d460d8f9f85e7975005d9bc22c4e5ac0f7c1a4" ++
  "5d12569a62807d3b9a02e5a530e773066f453d1f5b4c2e9cf7820283f742b9d5")
def pssE : Bytes := hex "010001"
-- tcId 1: valid signature (valid)
def pssMsg1 : Bytes := hex ""
def pssSig1 : Bytes := hex (
  "4f01e0c12b08625ecac89a69231906edf826380f37c959a96690d046316d68ff" ++
  "ce9d5c471694fcebfc6b45534864689256e4fc81c78e583f675d0c94b4496474" ++
  "51e81beff01a11a516d5e5ce3f1a910437cb8a3a5096b19fb15f4524a35b23d8" ++
  "9cdba12cf5b71aac1047b28c562df7c5542c34ce23a182cf7e0e231934b17294" ++
  "799d44877a1d68ef1b8f073619b7618e6b7c22db20030d98cf591ffc3d4da5f5" ++
  "8613ecd5ecfc3b40a1d02f40891ca43695cd4c088b05a8054c89c595a47e2748" ++
  "16f35384226f74459ee63e25a1bfc03c360490552ec38343f8ace502f065303b" ++
  "00bc0ec320711b211fde92e57feb9013c3609342495ec0d7cabdec21e54acc38")
-- tcId 2: valid signature (valid)
def pssMsg2 : Bytes := hex "0000000000000000000000000000000000000000"
def pssSig2 : Bytes := hex (
  "0658c68fe0895646056d9bca422a64fe48813b4e14f0c8c4122e56d345b6813d" ++
  "c6286ffde014617e351c7af0a0d2c0f285def79cb734e1e055a25fa6fddc1c07" ++
  "da17b4b235c637413b1849c24311fa72331f4c0458c364a4916de8619b884d7e" ++
  "37288fad12926fc091f4851686a04fd0a504dbce3db370663a6ea6128fea86c2" ++
  "ca94c63e0d34d7f2c845b5d71d9a5e544451f524a451acb85c49bba7864e0a34" ++
  "a48613a819caf3dfd0d510c940f1df21c3373915be1f3509a557fa4d5a4e9f27" ++
  "3e85467961133e2482c0907386454228fb0246638616fc31bbb6fa7c2361b803" ++
  "5994eec69a923f4c0bb0ba8696dfe8b1400c2398d7b343fdf498b1116c8de602")
-- tcId 67: s_len changed to 0 (invalid)
def pssMsg67 : Bytes := hex "313233343030"
def pssSig67 : Bytes := hex (
  "5e91b5dcbf02d6f19621d41a83dc8f15ea83c0edb83765ef029b0acac2e1ec89" ++
  "18b1d2afe1fadf11c48d27594cb9c01fed79d90e5d5a8085c438450111aa7d9f" ++
  "a39c2345b14fc3c2cb34128f86db5eb00bdf8dfe38d61f29a41fe31342e7aaef" ++
  "cb4b122eb5d63c2f5c263c8df8450e9428ffef974d535818d51dc03a7d60c8b2" ++
  "d16c999ae46d73ab40515fe601d9b89b1d09c6d60cd51639a97c1d211e097609" ++
  "ba5e8c319c6fbd21b34a634ec8fb8971c5aae21c70b847a4539cc10dc314ddd8" ++
  "a9629e8a0e51c66c0cb61fd1f7228c01c6769190abe9bac9a389780005001435" ++
  "8594e0fb20dbb458b12aa1346826cc9f7e9c5352b073d62853dafe77c848cb1f")
-- tcId 94: bit 7 of masked_db not cleared (invalid)
def pssMsg94 : Bytes := hex "313233343030"
def pssSig94 : Bytes := hex (
  "9c13d877ac2bd8c02c11e29ffcc0c1046dbc9870177e843c30b499c2bf7fd09d" ++
  "aa43469caf2b8c3e955ded95e4d62209f7571bb45593f4cd8b0c7bc9470a8a69" ++
  "3837248b5a7854dc8e37e752d949479272642994182061d7af80b0ac6f6e9848" ++
  "74c8cdc6a5d7d17dc9e9de5ad12120cdb9f6c0d09c0e11b87b3423e37ba9437a" ++
  "4f76cc1e6124579e5f79832b89710de1968ce46e3e69fa185c0a924e8cb5f996" ++
  "ee5963f6826dd37714de264d75545e8509caf8735330cde7ed4228e577947182" ++
  "7b83757c466022117c45d598f5a4a7fed7be4e1b4d320f894879061a75d1a41e" ++
  "fd8dcaf3c61733ed8ca2cc2f83714f8fdbc7a97cd6d6b97ea3d36ebd69890633")
-- tcId 96: last byte in em modified (invalid)
def pssMsg96 : Bytes := hex "313233343030"
def pssSig96 : Bytes := hex (
  "2b46a0aab5f573e32ffbcb411cd99d2f90aa9b1abbc600b0cda0d824f79020aa" ++
  "b47a2494caea20fc93017e77b99eb73a1f8a550b611e2747ad29207772629c2e" ++
  "c40918c07adef1c90c99a15cddb9eac88955b4093a9e743d2420b4647e167bff" ++
  "8ddb07ce197db89d8a7d3f327058a41cc459ed4f6d5d23dfc015479d95e195da" ++
  "37f5b1fc318a3f74a0ac5fe2b9569c7fd99b8eb3ed3967a5eda1d246a3b22554" ++
  "8f67ff860202033e7164d4b99dcf95f4232d18a7913f7258a33179133a6fb4ab" ++
  "5a4937b642eacb92908cf79495745abc583524cb0236fbfadd2c7e8b0a659701" ++
  "7912b4737fc01432625a508355869670bef25d32afe6753c38cfd96ec38953fb")
-- tcId 102: signature is n (invalid)
def pssMsg102 : Bytes := hex "313233343030"
def pssSig102 : Bytes := hex (
  "a2b451a07d0aa5f96e455671513550514a8a5b462ebef717094fa1fee82224e6" ++
  "37f9746d3f7cafd31878d80325b6ef5a1700f65903b469429e89d6eac8845097" ++
  "b5ab393189db92512ed8a7711a1253facd20f79c15e8247f3d3e42e46e48c98e" ++
  "254a2fe9765313a03eff8f17e1a029397a1fa26a8dce26f490ed81299615d981" ++
  "4c22da610428e09c7d9658594266f5c021d0fceca08d945a12be82de4d1ece6b" ++
  "4c03145b5d3495d4ed5411eb878daf05fd7afc3e09ada0f1126422f590975a19" ++
  "69816f48698bcbba1b4d9cae79d460d8f9f85e7975005d9bc22c4e5ac0f7c1a4" ++
  "5d12569a62807d3b9a02e5a530e773066f453d1f5b4c2e9cf7820283f742b9d5")
-- tcId 103: signature is not reduced (invalid)
def pssMsg103 : Bytes := hex "313233343030"
def pssSig103 : Bytes := hex (
  "675ee6980d92ab6d27c29fbb88a6b913cb0a42ba4f2bdfa35808166c454e708c" ++
  "d1e1a7e30d8e0e4e814ef107afc5d0d0e1831bccdc8092995c156a8d247b26aa" ++
  "0c14538423e4804be22fd2140c143515fb9abc828a7565e8bbb984d8cfd21fa2" ++
  "e5a897074437daf0324d18d2b2643d667a2fc4f286bf60c3e7d53e4a3f2f3fb1" ++
  "030098c673c19a8b4660fd934e702c0fa8a8aff154f6ee19afc7ea6cc7675002" ++
  "b9bf73f05c02944aecdd5f3c371f1a13c1d5f3128d2a754782958a05b341d185" ++
  "c1d6ff50ca68764b8966ddb089d4c66bd1d7afdeb01fd0fc7b46df3355c8db6c" ++
  "33dcbd125fee54eea860a94ccadfe789548256eb36ca481247719278299f5606" ++
  "00")
-- tcId 106: truncated signature (invalid)
def pssMsg106 : Bytes := hex "313233343030"
def pssSig106 : Bytes := hex (
  "68caf07e71ee654ffabf07d342fc4059deb4f7e5970746c423b1e8f668d53322" ++
  "75cc35eb61270aebd27855b1e80d59def47fe8882867fd33c2308c91976baa0b" ++
  "1df952caa78db4828ab81e79949bf145cbdfd1c4987ed036f81e8442081016f2" ++
  "0fa4b587574884ca6f6045959ce3501ae7c02b1902ec1d241ef28dee356c0d30" ++
  "d28a950f1fbc683ee7d9aad26b048c13426fe3975d5638afeb5b9c1a99d162d3" ++
  "a5810e8b074d7a2eae2be52b577151f76e1f734b0a956ef4f22be64dc20a81ad" ++
  "1316e4f79dff5fc41fc08a20bc612283a88415d41595bfea66d59de7ac12e230" ++
  "f72244ad9905aef0ead3fa41ed70bf4218863d5f041292f2d14ce0a7271c")
-- tcId 108: PKCS #1 v1.5 signature with SHA-256 (invalid)
def pssMsg108 : Bytes := hex "313233343030"
def pssSig108 : Bytes := hex (
  "1758eb94588e6fc4f50c1be1afcaa41027869f304cad513b1fb12c2f446d63cd" ++
  "c05c4830a7e3e630da7b2da4f7867cc173bf6420f9732277282596de41ded32e" ++
  "21d0cc31441174da8765f57419c7764ea758f55bc17646eb100c435d1ac0eed6" ++
  "fc7ba6de5f832094ee2f479979765e05ac9976788db3c241a9e32a0da864f001" ++
  "9a87646ba623d63f4411af5dee1be9ec488c7e3e1b231479de70b9ac5f78a17b" ++
  "1f4120aece45f26c07e7bb345fdfeb05e14bcaacc614672a465fc523624cb19f" ++
  "66f9c6c3f642b832ca44cb25176d679f0e05606c3fed022cac24c2bf960a406d" ++
  "48818e3eb7ed53b0446032469047dfed95fc18088c92d91d93722c47f88163a8")
-- Wycheproof rsa_pkcs1_2048_sig_gen_test.json, SHA-256 group
def pkcsN : Bytes := hex (
  "a2b451a07d0aa5f96e455671513550514a8a5b462ebef717094fa1fee82224e6" ++
  "37f9746d3f7cafd31878d80325b6ef5a1700f65903b469429e89d6eac8845097" ++
  "b5ab393189db92512ed8a7711a1253facd20f79c15e8247f3d3e42e46e48c98e" ++
  "254a2fe9765313a03eff8f17e1a029397a1fa26a8dce26f490ed81299615d981" ++
  "4c22da610428e09c7d9658594266f5c021d0fceca08d945a12be82de4d1ece6b" ++
  "4c03145b5d3495d4ed5411eb878daf05fd7afc3e09ada0f1126422f590975a19" ++
  "69816f48698bcbba1b4d9cae79d460d8f9f85e7975005d9bc22c4e5ac0f7c1a4" ++
  "5d12569a62807d3b9a02e5a530e773066f453d1f5b4c2e9cf7820283f742b9d5")
def pkcsE : Bytes := hex "010001"
def pkcsD : Bytes := hex (
  "7627eef3567b2a27268e52053ecd31c3a7172ccb9ddcee819b306a5b3c66b757" ++
  "3ca4fa88efc6f3c4a00bfa0ae7139f64543a4dac3d05823f6ff477cfcec84fe2" ++
  "ac7a68b17204b390232e110310c4e899c4e7c10967db4acde042dbbf19dbe00b" ++
  "4b4741de1020aaaaffb5054c797c9f136f7d93ac3fc8caff6654242d7821ebee" ++
  "517bf537f44366a0fdd45ae05b9909c2e6cc1ed9281eff4399f76c96b96233ec" ++
  "29ae0bbf0d752b234fc197389f51050aa1acd01c074c3ac8fbdb9ea8b651a959" ++
  "95e8db4ad5c43b6c8673e5a126e7ee94b8dff4c5afc01259bc8da76950bae6f8" ++
  "bae715f50985b0d6f66d04c6fef3b700720eecdcdf171bb7b1ecbe7289c467c1")
-- tcId 81:  (valid)
def pkcsMsg81 : Bytes := hex ""
def pkcsSig81 : Bytes := hex (
  "840f5dac53106dd1f9c57219224cf51289290c42f20466875ba8e830ac5690e5" ++
  "41536fcc8ab03b731f82bf66d83f194e7e180b3963ec7a2f3f7904a7ce49aed4" ++
  "7da4d4b79421eaf937d301b3e696169297b797c32c076a12be4de0b58e003c51" ++
  "23051a84a10c62f8dac2f42a8640008eb3c7cccd6760ff5b51b6897639225828" ++
  "45f048fb8150e5a7a6ca2eccc7bdc85349ad5b26c52137a79fa3fe5c29ab5cd7" ++
  "615013219c1941b6708e9c3c23feff5febaf0c8ebca5750b54e3e6e99a3e876b" ++
  "396f27860b7f3ec4e9191703c6332d944f6f69751167680c79c4f6b57f1cc875" ++
  "5d24b6ec158ccdbacdb23107a33cb6b332516c13274d1f9dccc21dced869e486")
-- tcId 84:  (valid)
def pkcsMsg84 : Bytes := hex "313233343030"
def pkcsSig84 : Bytes := hex (
  "1758eb94588e6fc4f50c1be1afcaa41027869f304cad513b1fb12c2f446d63cd" ++
  "c05c4830a7e3e630da7b2da4f7867cc173bf6420f9732277282596de41ded32e" ++
  "21d0cc31441174da8765f57419c7764ea758f55bc17646eb100c435d1ac0eed6" ++
  "fc7ba6de5f832094ee2f479979765e05ac9976788db3c241a9e32a0da864f001" ++
  "9a87646ba623d63f4411af5dee1be9ec488c7e3e1b231479de70b9ac5f78a17b" ++
  "1f4120aece45f26c07e7bb345fdfeb05e14bcaacc614672a465fc523624cb19f" ++
  "66f9c6c3f642b832ca44cb25176d679f0e05606c3fed022cac24c2bf960a406d" ++
  "48818e3eb7ed53b0446032469047dfed95fc18088c92d91d93722c47f88163a8")
-- Wycheproof rsa_signature_2048_sha256_test.json, group 1
-- tcId 1:  (valid)
def pkcsVMsg1 : Bytes := hex ""
def pkcsVSig1 : Bytes := hex (
  "840f5dac53106dd1f9c57219224cf51289290c42f20466875ba8e830ac5690e5" ++
  "41536fcc8ab03b731f82bf66d83f194e7e180b3963ec7a2f3f7904a7ce49aed4" ++
  "7da4d4b79421eaf937d301b3e696169297b797c32c076a12be4de0b58e003c51" ++
  "23051a84a10c62f8dac2f42a8640008eb3c7cccd6760ff5b51b6897639225828" ++
  "45f048fb8150e5a7a6ca2eccc7bdc85349ad5b26c52137a79fa3fe5c29ab5cd7" ++
  "615013219c1941b6708e9c3c23feff5febaf0c8ebca5750b54e3e6e99a3e876b" ++
  "396f27860b7f3ec4e9191703c6332d944f6f69751167680c79c4f6b57f1cc875" ++
  "5d24b6ec158ccdbacdb23107a33cb6b332516c13274d1f9dccc21dced869e486")
-- tcId 8: Missing NULL in the ASN encoding (acceptable)
def pkcsVMsg8 : Bytes := hex "313233343030"
def pkcsVSig8 : Bytes := hex (
  "095dad1fd82bcd36652a381b7f4dd656bd89b40aa58b56da4f6aa8247874b935" ++
  "e65d2b86752d537df7103884d39dd9ad3d65f87404526b09094c5615c6249979" ++
  "b0dc58d2199ae8696a5b76b4bb03eaf08c2ab6aec686c6b1b289c9b44f648bd3" ++
  "0cb1ac6a64a73d68e59cd05e7aa1b780f4bfd7b83dfe3b884ec11821a93dc5bb" ++
  "b47a00eea4557b6b96b5656276001f1f295ddbbbc511a99b9a665b9c2674c8af" ++
  "0d812286d0be3ce74817ba2cad283757de35dfb149f2835f60cb03ff155524a5" ++
  "7f78b148feceb84cd20b0ae22e3e48f433fbd9bfd60be8afec93165ee0310be9" ++
  "61d3695f309d031320c830aa6ba08b5a51d943797097c57630be391bd23736cc")
-- tcId 9: length of digestInfo uses long form encoding (invalid)
def pkcsVMsg9 : Bytes := hex "313233343030"
def pkcsVSig9 : Bytes := hex (
  "8a0e82d4f334aca72a718b6f8f643f69c6048d619d5eba71263a5d2d3ac7a7af" ++
  "133b780c7595ca2c982c006e861948f543cd0210c758691f9626842c25de2843" ++
  "ea314ca8eff285d47e0cffa54180af416004017034962a80a5959c3d3f1bfc15" ++
  "4a4824462a93c014f6dfe920824f414a6e30e0e5944d480b99949ec7bf64c4a7" ++
  "461575933b17d7d6b0178b5192392ace3ed8469e8ac1dacae51ad5d3ad73dcb2" ++
  "13e056d04596e64d8c0703def3110c7cecc93ba8ac8059f0f3d66b89d8712c62" ++
  "b41d407e4b4a104f4569558b0290c213cad6d0653898b9df8f4a453ab07d13bf" ++
  "b7598d505abbd0c4987e4f1ac66e1a523e113e370ab7cf990f0cc63f50f4f0a4")
-- tcId 24: appending 0's to digestInfo (invalid)
def pkcsVMsg24 : Bytes := hex "313233343030"
def pkcsVSig24 : Bytes := hex (
  "0e6eb88e130cf0d79056bdcb87f016f99edd9f35519c44bb509a38cd346d996e" ++
  "3d9b7b21a40fc976a935f2904a6423dc0f251d8a89c4e1424d3312b1e7e0c14f" ++
  "057fa3a45841dcda2bfcf107c2103c0475cbb34d4c769e98b08cbd35964aefc3" ++
  "a8dc4178725c16ed7da6b438107da2488af8fd5cb2c15a8849a531e1a955c40c" ++
  "d6c147956fc3e8a15a1082e9e9a7878efab929c50d52fd6c14cad0987f667221" ++
  "a0c8ab29a682de04e437b20c82e9a759291dabd22fb38e86121b71b3ab473ea0" ++
  "977441db6b137d01b63e328412996ccb8dc27e57c8cd6cbeb31e321160df29ea" ++
  "3151f34ba36846495b6e4bb766f0bcdba00062265ad7d01847e22c06a463dfeb")
-- Wycheproof ecdsa_secp256r1_sha256_p1363_test.json, group 1
def ecWPub : Bytes := hex (
  "042927b10512bae3eddcfe467828128bad2903269919f7086069c8c4df6c7328" ++
  "38c7787964eaac00e5921fb1498a60f4606766b3d9685001558d1a974e734151" ++
  "3e")
-- tcId 1: signature malleability (valid)
def ecWMsg1 : Bytes := hex "313233343030"
def ecWSig1 : Bytes := hex (
  "2ba3a8be6b94d5ec80a6d9d1190a436effe50d85a1eee859b8cc6af9bd5c2e18" ++
  "4cd60b855d442f5b3c7b11eb6c4e0ae7525fe710fab9aa7c77a67f79e6fadd76")
-- tcId 2: replaced r by r + n (invalid)
def ecWMsg2 : Bytes := hex "313233343030"
def ecWSig2 : Bytes := hex (
  "012ba3a8bd6b94d5ed80a6d9d1190a436ebccc0833490686deac8635bcb9bf53" ++
  "6900b329f479a2bbd0a5c384ee1493b1f5186a87139cac5df4087c134b491568" ++
  "47db")
-- tcId 11: Signature with special case values r=0 and s=0 (invalid)
def ecWMsg11 : Bytes := hex "313233343030"
def ecWSig11 : Bytes := hex (
  "0000000000000000000000000000000000000000000000000000000000000000" ++
  "0000000000000000000000000000000000000000000000000000000000000000")
-- tcId 13: Signature with special case values r=0 and s=n (invalid)
def ecWMsg13 : Bytes := hex "313233343030"
def ecWSig13 : Bytes := hex (
  "0000000000000000000000000000000000000000000000000000000000000000" ++
  "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551")
-- tcId 25: Signature with special case values r=n and s=0 (invalid)
def ecWMsg25 : Bytes := hex "313233343030"
def ecWSig25 : Bytes := hex (
  "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551" ++
  "0000000000000000000000000000000000000000000000000000000000000000")

/-! ## Wycheproof checks -/

def pssPub : RsaPublicKey := ⟨pssN, pssE⟩
def pkcsPriv : RsaPrivateKey := ⟨pkcsN, pkcsE, pkcsD⟩

-- The PKCS #1 groups use the same 2048-bit key as the PSS group.
#guard pkcsPriv.publicKey == pssPub
#guard rsaModBits pssN == 2048 && rsaModLen pssN == 256

-- RSASSA-PSS, tcId 1 and 2: valid.
#guard (rsaPss .sha256).verify pssPub pssMsg1 pssSig1
#guard (rsaPss .sha256).verify pssPub pssMsg2 pssSig2
-- tcId 67 (salt length 0), 94 (bit 7 of maskedDB set), 96 (last octet not
-- 0xbc), 102 (s = n), 103 (257 octets), 106 (truncated), 108 (a PKCS #1
-- v1.5 signature): invalid.
#guard !(rsaPss .sha256).verify pssPub pssMsg67 pssSig67
#guard !(rsaPss .sha256).verify pssPub pssMsg94 pssSig94
#guard !(rsaPss .sha256).verify pssPub pssMsg96 pssSig96
#guard !(rsaPss .sha256).verify pssPub pssMsg102 pssSig102
#guard !(rsaPss .sha256).verify pssPub pssMsg103 pssSig103
#guard !(rsaPss .sha256).verify pssPub pssMsg106 pssSig106
#guard !(rsaPss .sha256).verify pssPub pssMsg108 pssSig108
-- The same signature of tcId 1 is valid only with the 32-octet salt length.
#guard !rsaPssVerify sha256 20 pssPub pssMsg1 pssSig1

-- RSASSA-PKCS1-v1_5 signing, tcId 81 and 84: the reference signs to the
-- published signature, which verifies.
#guard (rsaPkcs1 .sha256).sign pkcsPriv pkcsMsg81 [] == some pkcsSig81
#guard (rsaPkcs1 .sha256).sign pkcsPriv pkcsMsg84 [] == some pkcsSig84
#guard (rsaPkcs1 .sha256).verify pssPub pkcsMsg81 pkcsSig81
#guard (rsaPkcs1 .sha256).verify pssPub pkcsMsg84 pkcsSig84
-- Verification, tcId 1: valid. tcId 9 (BER long-form length) and 24 (zeros
-- appended to the DigestInfo): invalid. tcId 8 (DigestInfo without the NULL
-- parameters) is "acceptable" to Wycheproof; RFC 8017 9.2 fixes T with the
-- NULL, so the reference refuses it.
#guard (rsaPkcs1 .sha256).verify pssPub pkcsVMsg1 pkcsVSig1
#guard !(rsaPkcs1 .sha256).verify pssPub pkcsVMsg8 pkcsVSig8
#guard !(rsaPkcs1 .sha256).verify pssPub pkcsVMsg9 pkcsVSig9
#guard !(rsaPkcs1 .sha256).verify pssPub pkcsVMsg24 pkcsVSig24
-- A PKCS #1 signature is not a PSS signature, and the wrong hash fails.
#guard !(rsaPss .sha256).verify pssPub pkcsMsg81 pkcsSig81
#guard !(rsaPkcs1 .sha384).verify pssPub pkcsMsg81 pkcsSig81

-- RSASSA-PSS signing round trip with a 32-octet salt; a salt of another
-- length is refused.
#guard ((rsaPss .sha256).sign pkcsPriv (ascii "sample") (List.replicate 32 (byte 0x5a))).map
  (fun s => (rsaPss .sha256).verify pssPub (ascii "sample") s) == some true
#guard (rsaPss .sha256).sign pkcsPriv (ascii "sample") (List.replicate 31 (byte 0x5a)) == none

-- ECDSA P-256 SHA-256 (r || s), tcId 1: valid. tcId 2 (r + n, longer), 11
-- (r = s = 0), 13 (r = 0, s = n), 25 (r = n, s = 0): invalid.
#guard (ecdsa secp256r1 .sha256).verify ecWPub ecWMsg1 ecWSig1
#guard !(ecdsa secp256r1 .sha256).verify ecWPub ecWMsg2 ecWSig2
#guard !(ecdsa secp256r1 .sha256).verify ecWPub ecWMsg11 ecWSig11
#guard !(ecdsa secp256r1 .sha256).verify ecWPub ecWMsg13 ecWSig13
#guard !(ecdsa secp256r1 .sha256).verify ecWPub ecWMsg25 ecWSig25

/-! ## A verifier that accepts everything does not meet the obligations

`SignatureScheme.Valid` alone allows it; `SignatureScheme.Matches` with each
reference does not. -/

/-- The scheme `R` with a verifier that returns `true` on every input. -/
def acceptAll {Priv Pub : Type} (R : SignatureScheme Priv Pub) : SignatureScheme Priv Pub :=
  { R with verify := fun _ _ _ => true }

example (h : SignatureHash) : ¬ (acceptAll (rsaPss h)).Matches (rsaPss h) := fun hm => by
  have h1 := hm.verify_eq ⟨[byte 5], [byte 3]⟩ [] []
  have h2 : rsaPssVerify h.fn h.fn.outLen ⟨[byte 5], [byte 3]⟩ [] [] = false :=
    rsaPssVerify_length (by decide)
  have h3 : true = false := h1.trans h2
  cases h3

example (h : SignatureHash) : ¬ (acceptAll (rsaPkcs1 h)).Matches (rsaPkcs1 h) := fun hm => by
  have h1 := hm.verify_eq ⟨[byte 5], [byte 3]⟩ [] []
  have h2 : rsaPkcs1Verify h ⟨[byte 5], [byte 3]⟩ [] [] = false := rsaPkcs1Verify_length (by decide)
  have h3 : true = false := h1.trans h2
  cases h3

example (c : EcdsaCurve) (h : SignatureHash) : ¬ (acceptAll (ecdsa c.curve h)).Matches (ecdsa c.curve h) :=
  fun hm => by
    have h1 := hm.verify_eq [] [] []
    have h2 : ecdsaVerifyDigest c.curve [] (h.fn.digest []) [] = false := ecdsaVerifyDigest_pub rfl
    have h3 : true = false := h1.trans h2
    cases h3

end CryptoSpec
