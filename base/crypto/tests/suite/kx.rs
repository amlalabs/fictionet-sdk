//! The key exchanges (X25519, P-256, P-384 and the ML-KEM-768 hybrid) against
//! published vectors, with round trips and refusal of bad shares.

use fictionet_crypto::{Error, KeyExchange, P256, P384, Random, X25519, X25519MlKem768};

// NIST ACVP-Server, ML-KEM-keyGen-FIPS203/internalProjection.json, ML-KEM-768.
/// The key generation seed: d then z.
const KEYGEN_SEED: &str = "\
    E582B7D75E6C80B05AE392A1FC9F7153B12390FD99930368CC67A768BAEBC8A01CDACB8740C0B87C\
    4A379575F187B367CBFA3B300BF591B109F79816E9CBE8F0";
/// The encapsulation key generated from it.
const KEYGEN_ENCAPSULATION_KEY: &str = "\
    28C793778741B80B02B4339F2AA4347255B099F17264E1B8CC0A2C7C2A1A79F7997B907FD0496C6E\
    6C8AD7714F5F339D75F11F625591A869BE1175AE47F05FD4313468232BA6957D7807B824F445AC99\
    A0D568AB1AD54DCA8249D1482E61275F52248C77F61A4248753188CD1794CD0A465EC0DC4B025985\
    C461B74E76286E4C37E77405695CC9FD0654374B427A20343AEC0FF1A187768273BFC4905472A1DA\
    387F14559D6CE87313F6A5B6138434539F9A13684055B177E543F8B40F432ABD7CC49989A50A9084\
    C660913F45A8593B17499BC4CF936C2BC1851421CB986808A0EF30AFE97AAB5B8B8EB3F0B3506A95\
    B91563A0E57DB7231044987EF141BDAB3537C316AD16F17805A81F29329879A94E96157E4B7447F7\
    D59603B21BD896CC47B7CD4E232322EB9C5D2215696BCFFCA3A04EFCC4C5D9CC39AC9A6E8700D38C\
    244B0169E7FA1FE81B4B10365E74E6A1F7F756D11ACDC84043F81006D62995376C22535958FEB53F\
    78117EE0F61C4C862640D06DC57A2B8BE62A41A642AF3BC63F6BAC98BBBBFF70570F37B8F8D9572F\
    2735657A6C98F96CAF57A849868720B2640B8BB2732237A1F984C18872D10289CE43C952C9257E06\
    529AEB76AFD127B17596FD25C5216C9CABD9B18EFC50E87BBB04568BB7D5C4E9288C006483AF5912\
    E19108573700BD10CD77224B80659EA75AA74270B33AC4008B738BFEE271E78658C8742FF13C96AD\
    0781A03C7576CA26DD58B52980BA58C0505E446AFA140CDCEA0490DB1F9B18815D4314B2459CACC5\
    62441C91F4084E5426C88E632CF7482E79907911D06473260835D7B85E7856A829AEA0381707B939\
    CE86882CC09C4448C6AE94A9C303107C5667EEFB8DF7763CC21189A3C590C40AA51F491503A7935E\
    C08F4FC300CBE607ED8C9100C29FBF45584B13C8D780069337AEC76C36CEB70373E2AB6E7B934B46\
    6F53FB32EAF040055496B8540E23A2A277E534468608D5EC0F8D38CEA5BBB806C1BF4F164F6AC826\
    FE733F95461E29DCC11200C0AADA1B8332023EAB329718CE25CC0A09555903F3578BBC863B1752CA\
    94365DA556DF54C3B7E05CBB7115FBC1B6C57A172C31B9906560C8FB54F3C563A2256CC073243B81\
    79B4A28D60E086CF51082EE429272996F0AABE03BA0EAFD3C8E7D954BD0933E2F60ED0C32CEDE7B8\
    20A28E48F3CA3C40913CCCAE2337ABFC59843F08C9863325D65A4E9E15C1F46172B118B2B5EB0F1D\
    5158A00134F27B085488C3A0621FE4E5678698250FB74EE5152E3E35A66544A05D279EA99131FBC1\
    5165060B90F88EEB7B20892A4DE4CB1683495BD7DA037966B47CC040F1764C5DEB06B5499D426739\
    1CEBBB47F734D8539E39528436A1858182854BF20B1F93279AFB706464C65CCC5AE099B37CC03556\
    C26ABF4C3F8B9BA3A936707211A49A59B268F5284F7970C77612719450377417428C4BA47C9CA115\
    CF95304C4759C5D8859B44985C06A6C924689237BA320D610960D61C53E85431789E67A40113F167\
    FF93429C264F6CABC95448C903437D39A6577BE0CF0012852AA476351A9046A110A1A625A3D74C91\
    0B78BCE9CFCA735E4F91B8A4C57DBE489E849446098AACF73070AEE638FCC8896473D3C159D3AFB4\
    B687B40DFBF371A9C2644B605187B71A14BC4C8678FE8247";

// NIST ACVP-Server, ML-KEM-encapDecap-FIPS203/internalProjection.json, ML-KEM-768
// encapsulation.
/// The encapsulation key.
const ENCAPSULATION_KEY: &str = "\
    9C6839354086919BC7B8A547FF18B523075FD1706856400952489E4CD13ED8B17A817A3076E0947B\
    860EC9558BD9D3C94DF5418A7A7301763999C09996715CE32AACFEF767A44969925949CC9B8120CB\
    78953BCF6FB8282427CB3F4CBBC50AB23274493A8BA7E5C09088160FDA731B55980867912BAC5312\
    5B27073BB502AFAC5E74973E0F3601DC50CE08CC7F3FA44CE331A43F9673BE745295E693077264A8\
    E238F0A912C0A59C44D561E2A8BD831541FE869B3110B051100DB3517F87510ECAD8651CE4998BB6\
    48002BA41A5351FA2A4ED94A58CB707214A59F8876176CF82FCEB99364971C7C0896E8B62C054446\
    3FF101983C2045981CCD9173EB33BA18483ED915BD11EA950DB3A8787C105263242E3A64C748B8B1\
    A5947880C5BF3896E08B4B9916A39FD70C2FF8BD041A2B18E251D16A276E38100A613EA96A86CB36\
    52DCC83F2D31CD9F8B79E42541A66752D191436CF5B5D8350EE7835CDB122855392C1DA5C33FDA12\
    AD1028F2806861A2AB9C63785FD11E220346322C250936AB819254734A8DC9241971AC90CDA6696A\
    DB90D1E327DC977841ABA38324C8FB2092784942003A0808E5546D034592F03BACC19E3138C9070C\
    CEA80A933D536C49E4771091AF8A70207D474574C64B9F1C8E47224174061117E98C18897A7B1B3C\
    4478C6558C321A89A84B6C508947CB61C89204FBCA43BCAA1D688F768B02E50BABEBF0C5FB8962B2\
    355973C4193FA92E0CE4B9F8473E154828C986BF63E1CD985C6F0462C9B4374594D226C5E99B8A84\
    4978DB8DD2839E27138AACF75E917635CEC4B407A54F184C22F62981B9F4552FB334FF2B7FF68B47\
    0FD61B993C32581CC0F39881A5A6A769A60297F4B0579ACBF52A8ABB143885886245CA2636E20498\
    959E4F2857AB96706E6409C4164BA88C7193E568E4446120215A6D8499C6B4BC559628A9F481C7DB\
    51E2E10DF1F4339A647B4CCC0405B79F70A90CA9A8AD07789222BA6E66C3AFF42B61BAA637AF1512\
    6C88B2E210A7CAD9CB08CBB5123A7F9BB4AD63DAAEA6B43F9AABA561212823CB898A676C967B2D64\
    F4B6333439F8993BD7B19687248926E077A9700431A59157B9668EE022B6D31343F15C08F1448887\
    7DFB30A552C06F96A16F354B9A3F19090B32A043B43256BA5B1088B56A4125588C8746D4099EA21C\
    4F33AD8C5C7C32286DEE2CA76FC2651D57AEE9D847824AC609B5BFD5C87316C2AFE0E153D6326AF8\
    9987ECB70CF0A0A77FA000E0E0ACC2685E2317429C3A7513F42873CB98F669703AE9146919226DB5\
    8D6C2B93B6F50C7CDAB677B505945A0F2523886C1B82A6A7CC7EBA9251096D88360D7EF6473ACBCD\
    359A0D20414B95C209B2413B1483A3A061386377B28E3896BCD8C5E2692681CC803E1694EFB6CE35\
    3082FFCA4079EA9BB7B2025BCB68990466ED2803AB11516D80325DC4CDE3DA9E020653E084C45F83\
    7C88711DF3AA6075741C1283121C8B1C691013969A62B2563E556206CF0810848691C7C408D01861\
    7A7300AD943E189A9B44512EF13B669831392F1329E2AC7C623AA044223079139B7F1C213E93682E\
    D86165468377D40884310163A5539F27745E667ADF506896BA933B002E4D50B2497ECFF09D0BBCA4\
    F7E6F9DB9E10C643D23701BD6385E163CF71C1E919A6E20A";
/// The encapsulation randomness m.
const ENCAPSULATION_SEED: &str = "4E77596168711E913965D8175AC3BD76AAB08B7F9385A02AE883CF6C6E17DD81";
/// The ciphertext made with it.
const CIPHERTEXT: &str = "\
    0385E8044D17E2B96B3F50ED28C2502216322AC33F69D2CE34F0A11E9B3DE339AEBE98283A6010A3\
    4BDC98B0E5BBE142A38575DA305066331D8D11D161F512B4B56B60FD049DFEE3771473253A0310CD\
    842C71CB7734474BFBDBBADD2B9B87C37804D8558B00D77B1F79F0FD2C94552A8D3B19FDD6A5511C\
    4EBEEA40AA839A489AEC636B510BF51BF3782F24F53F752EE2DB9FB4964E8379D0FA70603CB8C2C7\
    293BC35A56B818257B65FBE6B2C98178B61D7CEB58C7E1A9100650A945C739E3603C188BA3C17982\
    3950C6D874D7FC8F8DDB7A9EE941F4A78A0F8A1EAE080D4D77893AAEFB0DB452659B0275D1717363\
    90A1B23661C69058869A8C4D0BB46D1655858162012A057C7C067FD035D47D5D627E3CD27CD3CA02\
    1A34F8DB6695C7E581ECE67D898482D509E4DF61DCE5BBDFAAC89465A9209C547B4263E9155940F8\
    FCB1DA3A4A7D25DF2969F31644741A8C6FE8065D5F176214A4DB8FE76BF41869B0F22E1F5CF5C34A\
    5067B1D9F39F3AB4B0B9F6330D7CF6EC7477B53D9223FA70E4C680D49B32883D92B50C53CF9E6191\
    5437CF57ECA49D6BBC88C64CCB222D4F20227CCCD4F7E7C21F95CE74D6AB5DECE17F600AD1715248\
    648E4D1AF6FE41A02023EB5CFF871EC654756B7D156E601E82827E17DD0FE4F5357136120A810506\
    A40F28A0B860C3CE75BF7796653327939B507043AB8BE0175A9B312319818063AC40302EB42452DA\
    0B1CB9E3C2E43C49D740A03AC1B9057FB44EFF830D548D12585F50DBAF7404C2DFA7F4403DB8B7CE\
    E65DF528F575C7F552D0632553FC6C90A3B09C1114492392C165E9B1B0A10E9556C72CDE2BB23DF6\
    DA784521249EEC542012EC33599B97B95FF5234158A6D553B3BBAE9704E630D64A66D658F74F27C8\
    C30237E87686FB04551BB128D917305173E2788883352A0216FD8D0035D748C9B42A600073ADBA73\
    F851BB5ECA287AD325A3A3561769868C56E6D84FB661ED5A41649342EA342F82BE528FD9BB4F4924\
    52C0A9426ED8677113EC6F1CAC51233F0520425C3B27ACFAA0D25A07BC2CA01115C90432ED14A1F4\
    DDA693C6E704A16BECE8972D8218B62CEC4F255058988B224D86F2BDE4B221A3C672CB744CA8F915\
    8A4E5C97D0C56AF5DFC1C5F0191F64CB6D7AB86B14432ECEB5A3ED77A8D3EA651A07C9A0CF95E631\
    F41C2AB29191F66DD9A73271F47A455999C5FC8391550BBB346CA1BCAD598A32A50CB52281156874\
    F36DE9D8EA5860D99703EA3F4907C640B47A75A285B4347845CD6C94407995F569FD8A4B12461D82\
    36E4015AE000E2ACAF2BD9F8D28377EC0D9E4CAE714C481C5ABAE37448B3F84A291B84B4213C8FE1\
    F6E0FDFA1A6D1A52C974F795C5947F667A8DBE162983EC0C71C0F0237E6ED8BCB7AC9E4C73B5A1ED\
    85FD5E0FA2810C842D484D6F9DFCC8472F05683D9D1144EF6C36294BD06A019EFEC202FC46288EBA\
    2ADE82AA3363FAF32B9B027C75A7D615845CF2EC538141F1746009737600F697CC8D90C80C1E19F1\
    AB2C08646C0E3958";
/// The shared secret.
const SHARED_SECRET: &str = "79D74F6C6C2D916BEC47BD828FD9B67295A37F54927FAB1263C0D122F1C6F1ED";

struct Closure<F>(F);

impl<F: FnMut(&mut [u8])> Random for Closure<F> {
    fn fill(&mut self, out: &mut [u8]) {
        (self.0)(out);
    }
}

#[test]
fn published_mlkem_key_generation_and_encapsulation() {
    let mut seed = hex(KEYGEN_SEED).into_iter().chain([1; 32]);
    let mut offer = [0; X25519MlKem768::SHARE];
    let secret = X25519MlKem768::start(
        &mut Closure(|out: &mut [u8]| {
            for byte in out {
                *byte = seed.next().unwrap();
            }
        }),
        &mut offer,
    )
    .unwrap();
    assert_eq!(&offer[..1184], hex(KEYGEN_ENCAPSULATION_KEY));
    assert!(seed.next().is_none());
    let _ = secret;
    let encapsulation_key = hex(ENCAPSULATION_KEY);
    let mut offer = [0; X25519MlKem768::SHARE];
    offer[..1184].copy_from_slice(&encapsulation_key);
    X25519::start(
        &mut Closure(|out: &mut [u8]| out.fill(1)),
        &mut offer[1184..],
    )
    .unwrap();
    let mut seed = [1; 32].into_iter().chain(hex(ENCAPSULATION_SEED));
    let mut answer = [0; X25519MlKem768::REPLY];
    let mut shared = [0; X25519MlKem768::SECRET];
    X25519MlKem768::start_and_complete(
        &mut Closure(|out: &mut [u8]| {
            for byte in out {
                *byte = seed.next().unwrap();
            }
        }),
        &offer,
        &mut answer,
        &mut shared,
    )
    .unwrap();
    assert!(seed.next().is_none());
    assert_eq!(&answer[..1088], hex(CIPHERTEXT));
    assert_eq!(&shared[..32], hex(SHARED_SECRET));
}

fn hex(s: &str) -> Vec<u8> {
    let s: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    assert_eq!(s.len() % 2, 0);
    s.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).unwrap())
        .collect()
}

#[derive(Clone)]
struct Stream {
    state: u64,
    count: usize,
}

impl Random for Stream {
    fn fill(&mut self, out: &mut [u8]) {
        for byte in out {
            self.state ^= self.state << 13;
            self.state ^= self.state >> 7;
            self.state ^= self.state << 17;
            *byte = self.state.to_le_bytes()[0];
            self.count += 1;
        }
    }
}

fn check_lengths<K: KeyExchange>(
    random: &mut Stream,
    secret: &K::Active,
    offer: &[u8],
    answer: &[u8],
) {
    let mut reply = vec![0; K::REPLY];
    let mut shared = vec![0; K::SECRET];
    for len in [0, K::SHARE - 1, K::SHARE + 1] {
        assert!(matches!(
            K::start(random, &mut vec![0; len]),
            Err(Error::Length)
        ));
        assert!(matches!(
            K::start_and_complete(random, &vec![0; len], &mut reply, &mut shared),
            Err(Error::Share)
        ));
    }
    for len in [0, K::REPLY - 1, K::REPLY + 1] {
        assert!(matches!(
            K::start_and_complete(random, offer, &mut vec![0; len], &mut shared),
            Err(Error::Length)
        ));
        assert!(matches!(
            K::complete(secret, &vec![0; len], &mut shared),
            Err(Error::Share)
        ));
    }
    for len in [0, K::SECRET - 1, K::SECRET + 1] {
        assert!(matches!(
            K::start_and_complete(random, offer, &mut reply, &mut vec![0; len]),
            Err(Error::Length)
        ));
        assert!(matches!(
            K::complete(secret, answer, &mut vec![0; len]),
            Err(Error::Length)
        ));
    }
    assert!(matches!(
        K::start_and_complete(random, &vec![0; K::SHARE], &mut reply, &mut shared),
        Err(Error::Share)
    ));
    assert!(matches!(
        K::complete(secret, &vec![0; K::REPLY], &mut shared),
        Err(Error::Share)
    ));
}

fn properties<K: KeyExchange>()
where
    K::Active: Clone,
{
    for seed in 1..=64 {
        let mut random = Stream {
            state: seed,
            count: 0,
        };
        let mut replay = random.clone();
        let mut offer = vec![0; K::SHARE];
        let mut replayed_offer = vec![0; K::SHARE];
        let secret = K::start(&mut random, &mut offer).unwrap();
        let replayed_secret = K::start(&mut replay, &mut replayed_offer).unwrap();
        assert_eq!(offer, replayed_offer);
        assert_eq!(random.count, replay.count);
        assert!(random.count > 0);
        let before = random.count;
        let mut answer = vec![0; K::REPLY];
        let mut shared = vec![0; K::SECRET];
        K::start_and_complete(&mut random, &offer, &mut answer, &mut shared).unwrap();
        let mut replayed_answer = vec![0; K::REPLY];
        let mut replayed_shared = vec![0; K::SECRET];
        K::start_and_complete(
            &mut replay,
            &offer,
            &mut replayed_answer,
            &mut replayed_shared,
        )
        .unwrap();
        assert_eq!(answer, replayed_answer);
        assert_eq!(shared, replayed_shared);
        assert_eq!(random.count, replay.count);
        assert!(random.count > before);
        let mut finished = vec![0; K::SECRET];
        K::complete(&secret, &answer, &mut finished).unwrap();
        assert_eq!(shared, finished);
        K::complete(&secret.clone(), &answer, &mut finished).unwrap();
        assert_eq!(shared, finished);
        K::complete(&replayed_secret, &answer, &mut finished).unwrap();
        assert_eq!(shared, finished);
        check_lengths::<K>(&mut random, &secret, &offer, &answer);
    }
}

#[test]
fn all_exchanges_agree_clone_replay_and_refuse_bad_lengths() {
    properties::<X25519>();
    properties::<P256>();
    properties::<P384>();
    properties::<X25519MlKem768>();
}

#[test]
fn published_x25519() {
    // RFC 7748 section 6.1, Alice and Bob.
    let alice = hex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a");
    let bob = hex("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb");
    let mut public = [0; X25519::SHARE];
    let secret = X25519::start(
        &mut Closure(|out: &mut [u8]| out.copy_from_slice(&alice)),
        &mut public,
    )
    .unwrap();
    assert_eq!(
        public.as_ref(),
        hex("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a")
    );
    let mut answer = [0; X25519::REPLY];
    let mut shared = [0; X25519::SECRET];
    X25519::start_and_complete(
        &mut Closure(|out: &mut [u8]| out.copy_from_slice(&bob)),
        &public,
        &mut answer,
        &mut shared,
    )
    .unwrap();
    assert_eq!(
        answer.as_ref(),
        hex("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f")
    );
    let expected = hex("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742");
    assert_eq!(shared.as_ref(), expected);
    let mut completed = [0; X25519::SECRET];
    X25519::complete(&secret, &answer, &mut completed).unwrap();
    assert_eq!(completed.as_ref(), expected);
    // RFC 7748 section 5.2, first X25519 scalar multiplication.
    let scalar = hex("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4");
    let mut unused = [0; X25519::SHARE];
    let secret = X25519::start(
        &mut Closure(|out: &mut [u8]| out.copy_from_slice(&scalar)),
        &mut unused,
    )
    .unwrap();
    X25519::complete(
        &secret,
        &hex("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c"),
        &mut completed,
    )
    .unwrap();
    assert_eq!(
        completed.as_ref(),
        hex("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552")
    );
}

fn curve_vector<K: KeyExchange>(
    scalar: &[u8],
    public: &[u8],
    responder: &[u8],
    answer: &[u8],
    expected: &[u8],
) {
    let mut offer = vec![0; K::SHARE];
    let secret = K::start(
        &mut Closure(|out: &mut [u8]| out.copy_from_slice(scalar)),
        &mut offer,
    )
    .unwrap();
    assert_eq!(offer, public);
    let mut offered_answer = vec![0; K::REPLY];
    let mut shared = vec![0; K::SECRET];
    K::start_and_complete(
        &mut Closure(|out: &mut [u8]| out.copy_from_slice(responder)),
        public,
        &mut offered_answer,
        &mut shared,
    )
    .unwrap();
    assert_eq!(offered_answer, answer);
    assert_eq!(shared, expected);
    let mut completed = vec![0; K::SECRET];
    K::complete(&secret, answer, &mut completed).unwrap();
    assert_eq!(completed, expected);
    let mut random = Closure(|out: &mut [u8]| out.fill(1));
    // The point at infinity, compressed form, and an off-curve uncompressed point.
    for bytes in [
        &[0][..],
        &public[..=public.len() / 2],
        &vec![4; public.len()],
    ] {
        assert!(matches!(
            K::start_and_complete(&mut random, bytes, &mut offered_answer, &mut shared),
            Err(Error::Share)
        ));
        assert!(matches!(
            K::complete(&secret, bytes, &mut completed),
            Err(Error::Share)
        ));
    }
}

#[test]
fn published_nist_curves() {
    // RFC 5903 section 8.1. TLS adds the SEC1 uncompressed point prefix.
    curve_vector::<P256>(
        &hex("C88F01F510D9AC3F70A292DAA2316DE544E9AAB8AFE84049C62A9C57862D1433"),
        &hex(
            "04 DAD0B65394221CF9B051E1FECA5787D098DFE637FC90B9EF945D0C3772581180
                 5271A0461CDB8252D61F1C456FA3E59AB1F45B33ACCF5F58389E0577B8990BB3",
        ),
        &hex("C6EF9C5D78AE012A011164ACB397CE2088685D8F06BF9BE0B283AB46476BEE53"),
        &hex(
            "04 D12DFB5289C8D4F81208B70270398C342296970A0BCCB74C736FC7554494BF63
                 56FBF3CA366CC23E8157854C13C58D6AAC23F046ADA30F8353E74F33039872AB",
        ),
        &hex("D6840F6B42F6EDAFD13116E0E12565202FEF8E9ECE7DCE03812464D04B9442DE"),
    );
    // RFC 5903 section 8.2.
    curve_vector::<P384>(
        &hex("099F3C7034D4A2C699884D73A375A67F7624EF7C6B3C0F160647B67414DCE655E35B538041E649EE3FAEF896783AB194"),
        &hex("04 667842D7D180AC2CDE6F74F37551F55755C7645C20EF73E31634FE72B4C55EE6DE3AC808ACB4BDB4C88732AEE95F41AA
                 9482ED1FC0EEB9CAFC4984625CCFC23F65032149E0E144ADA024181535A0F38EEB9FCFF3C2C947DAE69B4C634573A81C"),
        &hex("41CB0779B4BDB85D47846725FBEC3C9430FAB46CC8DC5060855CC9BDA0AA2942E0308312916B8ED2960E4BD55A7448FC"),
        &hex("04 E558DBEF53EECDE3D3FCCFC1AEA08A89A987475D12FD950D83CFA41732BC509D0D1AC43A0336DEF96FDA41D0774A3571
                 DCFBEC7AACF3196472169E838430367F66EEBE3C6E70C416DD5F0C68759DD1FFF83FA40142209DFF5EAAD96DB9E6386C"),
        &hex("11187331C279962D93D604243FD592CB9D0A926F422E47187521287E7156C5C4D603135569B9E9D09CF5D4A270F59746"),
    );
}

#[test]
fn hybrid_refuses_noncanonical_encapsulation_keys_and_low_order_x25519() {
    let mut random = Closure(|out: &mut [u8]| out.fill(1));
    let mut offer = [0; X25519MlKem768::SHARE];
    let secret = X25519MlKem768::start(&mut random, &mut offer).unwrap();
    let mut answer = [0; X25519MlKem768::REPLY];
    let mut shared = [0; X25519MlKem768::SECRET];
    X25519MlKem768::start_and_complete(&mut random, &offer, &mut answer, &mut shared).unwrap();
    let invalid_secret = (
        secret.0.clone(),
        libcrux_ml_kem::mlkem768::MlKem768PrivateKey::from([0; 2400]),
    );
    let mut out = [0; X25519MlKem768::SECRET];
    assert!(matches!(
        X25519MlKem768::complete(&invalid_secret, &answer, &mut out),
        Err(Error::Share)
    ));
    let mut invalid = offer;
    invalid[..3].fill(0xff);
    assert!(matches!(
        X25519MlKem768::start_and_complete(&mut random, &invalid, &mut answer, &mut shared),
        Err(Error::Share)
    ));
    invalid = offer;
    invalid[1184..].fill(0);
    assert!(matches!(
        X25519MlKem768::start_and_complete(&mut random, &invalid, &mut answer, &mut shared),
        Err(Error::Share)
    ));
    let mut invalid = answer;
    invalid[1088..].fill(0);
    assert!(matches!(
        X25519MlKem768::complete(&secret, &invalid, &mut out),
        Err(Error::Share)
    ));
    // FIPS 203 decapsulation uses implicit rejection for a full-size altered ciphertext.
    invalid = answer;
    invalid[0] ^= 1;
    let mut altered = [0; X25519MlKem768::SECRET];
    let mut original = [0; X25519MlKem768::SECRET];
    X25519MlKem768::complete(&secret, &invalid, &mut altered).unwrap();
    X25519MlKem768::complete(&secret, &answer, &mut original).unwrap();
    assert_ne!(altered, original);
}

#[test]
fn x25519_refuses_low_order_points_and_accepts_the_high_bit_encoding() {
    let mut random = Closure(|out: &mut [u8]| out.fill(1));
    let mut offer = [0; X25519::SHARE];
    let secret = X25519::start(&mut random, &mut offer).unwrap();
    let mut low = [0; 32];
    low[0] = 1;
    let mut reply = [0; X25519::REPLY];
    let mut shared = [0; X25519::SECRET];
    assert!(matches!(
        X25519::start_and_complete(&mut random, &low, &mut reply, &mut shared),
        Err(Error::Share)
    ));
    assert_eq!(
        X25519::complete(&secret, &low, &mut shared),
        Err(Error::Share)
    );
    // RFC 7748 section 5: the high bit of an X25519 input is masked.
    let mut high = offer;
    high[31] ^= 0x80;
    let mut high_shared = [0; X25519::SECRET];
    let mut offer_shared = [0; X25519::SECRET];
    X25519::complete(&secret, &high, &mut high_shared).unwrap();
    X25519::complete(&secret, &offer, &mut offer_shared).unwrap();
    assert_eq!(high_shared, offer_shared);
}
