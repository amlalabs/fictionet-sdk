//! The TLS 1.2 key schedule against NIST CAVP and ACVP vectors, with its
//! length checks and the Finished labels kept apart.

use fictionet_crypto::{Error, Sha256, Sha384, tls12};
use fictionet_kdf::IncrementalHash;

fn hex(text: &str) -> Result<Vec<u8>, Error> {
    let mut digits = text.bytes().filter(|b| !b.is_ascii_whitespace());
    let mut out = Vec::new();
    while let Some(high) = digits.next() {
        let low = digits.next().ok_or(Error::Length)?;
        let digit = |b: u8| match b {
            b'0'..=b'9' => Ok(b - b'0'),
            b'a'..=b'f' => Ok(b - b'a' + 10),
            b'A'..=b'F' => Ok(b - b'A' + 10),
            _ => Err(Error::Length),
        };
        out.push(digit(high)? * 16 + digit(low)?);
    }
    Ok(out)
}

fn check_key_block<H: IncrementalHash, const KEY: usize, const IV: usize>(
    master: &[u8],
    server: &[u8],
    client: &[u8],
    published: &[u8],
) -> Result<(), Error> {
    let block = tls12::key_block::<H, KEY, IV>(master, server, client)?;
    let mut output = block
        .client_write_key
        .iter()
        .chain(&block.server_write_key)
        .chain(&block.client_write_iv)
        .chain(&block.server_write_iv);
    let length = KEY
        .checked_add(IV)
        .and_then(|sum| sum.checked_mul(2))
        .ok_or(Error::Length)?;
    for byte in published.get(..length).ok_or(Error::Length)? {
        assert_eq!(output.next(), Some(byte));
    }
    assert!(output.next().is_none());
    Ok(())
}

/// One TLS 1.2 KDF case, every value as hex.
struct CavpCase {
    premaster: &'static str,
    client_hello: &'static str,
    server_hello: &'static str,
    client_random: &'static str,
    server_random: &'static str,
    master: &'static str,
    keys: &'static str,
}

fn cavp<H: IncrementalHash>(case: &CavpCase) -> Result<(), Error> {
    let premaster = hex(case.premaster)?;
    let client_hello = hex(case.client_hello)?;
    let server_hello = hex(case.server_hello)?;
    let master = hex(case.master)?;
    assert_eq!(
        tls12::master_secret::<H>(&premaster, &client_hello, &server_hello)?.as_ref(),
        master
    );
    let mut prf = [0; 48];
    tls12::prf::<H>(
        &premaster,
        b"master secret",
        [&client_hello, &server_hello],
        &mut prf,
    )?;
    assert_eq!(prf.as_ref(), master);
    let client = hex(case.client_random)?;
    let server = hex(case.server_random)?;
    let keys = hex(case.keys)?;
    let mut expansion = vec![0; keys.len()];
    tls12::prf::<H>(
        &master,
        b"key expansion",
        [&server, &client],
        &mut expansion,
    )?;
    assert_eq!(expansion, keys);
    check_key_block::<H, 16, 4>(&master, &server, &client, &keys)?;
    check_key_block::<H, 32, 4>(&master, &server, &client, &keys)?;
    check_key_block::<H, 32, 12>(&master, &server, &client, &keys)?;
    Ok(())
}

// NIST CAVP TLS KDF, tls.zip / tls.rsp, TLS 1.2 SHA-256 and SHA-384 groups.
// Each case gives the pre-master secret, the two hello randoms, the two
// key expansion randoms, the master secret and the key block.
const CAVP_SHA256: [CavpCase; 10] = [
    CavpCase {
        premaster: "f8938ecc9edebc5030c0c6a441e213cd24e6f770a50dda07876f8d55da062bcadb386b411fd4fe4313a604fce6c17fbc",
        client_hello: "36c129d01a3200894b9179faac589d9835d58775f9b5ea3587cb8fd0364cae8c",
        server_hello: "f6c9575ed7ddd73e1f7d16eca115415812a43c2b747daaaae043abfb50053fce",
        client_random: "62e1fd91f23f558a605f28478c58cf72637b89784d959df7e946d3f07bd1b616",
        server_random: "ae6c806f8ad4d80784549dff28a4b58fd837681a51d928c3e30ee5ff14f39868",
        master: "202c88c00f84a17a20027079604787461176455539e705be730890602c289a5001e34eeb3a043e5d52a65e66125188bf",
        keys: "d06139889fffac1e3a71865f504aa5d0d2a2e89506c6f2279b670c3e1b74f531016a2530c51a3a0f7e1d6590d0f0566b2f387f8d11fd4f731cdd572d2eae927f6f2f81410b25e6960be68985add6c38445ad9f8c64bf8068bf9a6679485d966f1ad6f68b43495b10a683755ea2b858d70ccac7ec8b053c6bd41ca299d4e51928",
    },
    CavpCase {
        premaster: "b9664b35350787f891966cc494cc29340fa6e7d2db0e85ef648b640129749988fcf7c49c17989b041745d768203a554e",
        client_hello: "2bde249495f104e65b3b07cc88e940cd0d31c7ab6e3990dc253ff32826eea720",
        server_hello: "cf08c14548ac478165b03c1c08bba0ff5959a0ded3da678f03febae4a28c05cd",
        client_random: "284806ac208958e6fff30ebf99d908cb00fc5af915a19a5b34cac30340031f65",
        server_random: "d2ec44801e16c23e9d4cfe4c5c238523860dcca2b3f7dea5409fb31fceefa713",
        master: "918b60d280f8471784392edbb9dd1fef7a78f823672a78fdb62822707e717a6d1ef54ca58f0b3b84a6fa092eb27089dd",
        keys: "1910e1496131f7ef05a7a568fffe7a3d3073e4f08500c97fce69d1c42a4ccf7553e52bc1ce84b760214f2632fee46ab0c4fb2bbe1214a560c7b041cbf4be44162d559ed8e8b34ab847f66aa5e948bef5a336d9d5c1e58b9ec4484f2024c4c453d87f1e9542556fe4f4615e2bdc20f74af7cf2311bd2a02bd415868339d50414d",
    },
    CavpCase {
        premaster: "3d72d5e9646ef7b72e13fed5152f406e1e2a697daeee4f06d06dee0809d673fb23a49e23b3d89743581eb5d3ea172619",
        client_hello: "fa945b0a920a2959bef98524cb930c4a168ebf9d0f8853e05e66bb512a8bdcd7",
        server_hello: "264cb1fda44e3762131d8251aa8f39a80308ab4dad6153d5af076c0011190a2d",
        client_random: "0ef8bd7b2ec845c1757a50638eb43350b56696973cb7f0fd4ca5337b811fc951",
        server_random: "f3b23d9557df8fd110c136adb7d22c1111621360cd3259334477afb7556bd1e2",
        master: "794a9637f27c39b4b544665712760d6cf1a54f5b05f809ce16297f5cf2c7dc37874fdd472302ab16c99adf5648ef154c",
        keys: "04ae3b74f9a6770d654b5db2116d9b7652ee5ab023f7731509a2910d9c28862f0170f7fead6077c3544a1b75a972770840ed6c3982b3457d241a455549c0cf860410bf3678655a34e33ce3fe1be0c3e82b144323e85e6d6d16a44b6ccf14b6e68654e9d208168a3ad491390ea146b6fc1c57345536ff10c49d0053b7446834fe",
    },
    CavpCase {
        premaster: "5752929f45b56fd50de0bfee06a68f13ff4a089833951053c84de732940f07cb1100c17e8866e338e5bcc5fd911e4804",
        client_hello: "b70779034a1a82e579075fa010a803d46a5133ca0dc84e911dfbb4bd8f15dce9",
        server_hello: "d0d3014066670b1c0003b82f45e130f3f60be8eaab2f07f71199de5ae9cf73d6",
        client_random: "781c8ce7911b303372a7d521cd3cfa9ac60d0dc021f59108404a20c2e274636d",
        server_random: "64dc931f151f20481b1974d94b02c2d3b8100f9f9a6fa32b75c759f7e55c0b11",
        master: "90c6c091fd384c5384fef2a2cb9ab65ab69c1edeb8539d2a1354281285c277671ea82544f248dbce7a9a62748fbd119f",
        keys: "63a90ddc34e66faa4059194d5a27544b2d1335cf09ca4c7c0e561a0110ea5fe06fc82d244b391f4b15797001acaa7d01fc7d353647e8f2ff071ff5d39a21659b946740a0e5aba9f991020eaa96fc0e3fceeae306428af45cec8c203938d72064a57126956a3013d75d2d251dbe1efd7e1eefc87dcce58a6e2ebf628d1508c6f8",
    },
    CavpCase {
        premaster: "9857993726cf7a7696eae8301db989510134c71f43245134b0434a8e4b33f941b3cfbc39030fc469d5c6c407924287d7",
        client_hello: "a7b6b97c1814edbacabbfd4c8b1e58ce2301775075078dee0993965a331600a6",
        server_hello: "560b66ade94dab52c4a4a7338da0082b374d7e046aa154d6f1930d0baad36b65",
        client_random: "d6abd02b8314daf219ead0520085999a227e3ef1218acd3dc8f1d6898ca36b3c",
        server_random: "3c39eb395b3ee4cf681772d9bf563c5bde7116688a927c8bea1d55c6f0bed7a9",
        master: "8f1f02936082d2746987155f33941d6c5b33d5e3454d855e0860915fc1a497f8a0a9d39891a7270c60303dfff98e3829",
        keys: "8983d8a3a4687781f29b37a1be09db33dac94117992c996e77fb8298207e0aafea51bc829727c3488a5847348612690c3c234ea6914b15afb9f03e57f88e4388b036a57c2c59ed9a2a94bf035f4f29eeddc94bde25bb8f41b9e0c97932aaf461759e1053a884375f5563cc6f54a0102498329c2f96785e7df80f63afa3717784",
    },
    CavpCase {
        premaster: "9a2ca3a9e60cb6f1686de49b1a8846499623a5ca488188a5942ed4e0d28c0e369973da5a1b9d234f538377bb10ed691f",
        client_hello: "6d1d7410d7f93c0dba6d211a25840fd0160041955b95b4bf60b6a3944f2d2e7c",
        server_hello: "e60914092f810b6ed410fc012ea7b1194e008c062ccb08a72cb7c266b1d2ddaf",
        client_random: "6cd6970b920a765821045273ec8a853447e57572e4dc1231112dde397d4d1ceb",
        server_random: "c84506e89c46fbde8fd3559e1f5aab76c89c7e2807d1ea228f4c4145425d0822",
        master: "b61405b0895cda65619244f3a13b1db2ce8d80ef84778a34b46f01e1fecb0f4e4e23efb1d311355d3a642ef32d7d3205",
        keys: "070925afd7a8b57c92092a92786970a934414a84442c107017377255acbe39451133937cedd0bd8e64acc9dc5658156b8b72694ef23a52053dd7fc6d92a9c7811bc99d315e2b0363603add034dc4199a740d2adb96cc04742c2e1dd82d229ad4c9ace562ed6f636bf0f67dcac436ad2e14f381d3d5dc9198213b604dddbab987",
    },
    CavpCase {
        premaster: "eb1dff856092125555b7607f2bae617685a7a94f521b975b356e5da5cf28fe9f872d5388d6df8771d277059548b7aae6",
        client_hello: "e9b1ee9a84f81112c1cc2195969b2f6ac644216d0ec5384e607e89e8b2bb64d1",
        server_hello: "fdabbe6a2ffefa6c79ec1a78a9e57d5ce0b0c7b4ae7c132b4320326917034bd4",
        client_random: "59f7c42a19df4fc32c73e1c3e5e16308bd9eeedd309719ac34568872d40cd4ba",
        server_random: "00d2d30f3680f0ce1058ec9e1affa8d96236ea45349abbf1ef4806b401fd3f92",
        master: "e2b37e5c9a7a01a00ebb44e4c04e5475112db2573dcb5c6cf1e23743c9ccb94200b0e54df04ba582bba0ca064ef2abb2",
        keys: "5b4c813c4baf8b20982ef1dd59f27371e3996ce6128b6340c702758cb7fc341b5009b26232e8fef13786eb92596d9548ebd1ed5d5f427e01f7fe10d22b35f21abfbcaecf0a22adc296fb4064d3db617ef91996aa4477c5fd1184dcc596e257246fd3c7bc011cdab124a4827badb8a2b6ea4e07fbba8c584e8cf6605da0a297c6",
    },
    CavpCase {
        premaster: "8d4b3b54077716a695e6e16311feb61baf5343f08dff3264ee3654e4be2a1b1ae043091d0a4a74c048f014179292095c",
        client_hello: "41d65c961147c32965d73e02a7b60e1899e530fb0f8d1ac9e8b21550646a9b3b",
        server_hello: "90b176781dd59ebf1db934e115a7277ddbe48a2c57a2b0e8cb2150e510358abb",
        client_random: "e9286dda30267bd6bb551df24a8cd553330a7f71c7d394d9c074ef5e0a982ef5",
        server_random: "156874a0455050811e97cacad246a581cbeebb4154db8a77659b6b03505399b6",
        master: "b54ac524c6a11efa6867edd191137c9869230d98ac1e114a6ef856baecdbe8336d3f28e615549f868d5a320b15b05bd2",
        keys: "abc6102d1b6a0af10abfd22583688805e3a60d05b846a2d533c9449cbf66ab976c8131a5931eb8d3fced77e7c9c7ab9f188a5caf67149dee17bdad25b4b58e34f6d279ed80af1c741c06a36521b1a609a8b7ebc58c0d9beb7d460e0d880b204a6a07042af22c1a5bfd5c665a633a45a377022c771af0f081e3ba4dcaf4c944d5",
    },
    CavpCase {
        premaster: "b25f541c189a0fa43e5080f2e96d256551b5bc7dc814bf9d7881f5e841957c3f696fb086c0a3572344c3762e52db7c9e",
        client_hello: "5aba951a7cc12641c521e24eff574f6fd11436e953c1c1bb9597787b338a4ef9",
        server_hello: "f027bc29bec557d7abac8c6ce0fc99e3a8d337d2f75d6c1bec0c7d17dc8b4e6a",
        client_random: "9a9b21ecef3c081a36d37e6a584a40336688c0bdd0c0c1896d963785ee2cb1f9",
        server_random: "10d160e312b34f6c23e2aa5216327bfea556f85144a8dfdd1477200289401947",
        master: "32b590d9e131cb3091cf97f123ca8127f4703a0c41cf3b86fbc05adf8dced5b1edcb8955fcde9394af91476c396159f7",
        keys: "8b0d20f2b31c077b4014c908181bdeabefc71b64e2c2a8665a3209716be71d04736bec21df262a752566494608025a4b8fd3c20a38fa6aaee309a70e9db0a2ebcffdeba371c9535dbea8cf33b059a642d14abecc8b6b2ee5784416d9ce4524362ed33b9d541715c587ec021a99072c4eb41b033eae7dbfabd42387130fa3da4a",
    },
    CavpCase {
        premaster: "4dc7d559a1c8f5559cfa3951b7af016ec9107e5980345ef379e18c38b0f40a91564b6c1cc4a92a9c5c0ec2e480393544",
        client_hello: "63a017a298ce2aefdd9cd6ad9235e10e288360632bad78ec0f1585c578359593",
        server_hello: "4bb4e3c67300cfc977275d02931b96ceb8be7f0563f8fbba5c3c3740ae01921e",
        client_random: "b0bb551c8111f16c928e112dc0042ba97c58e5a1b788242324212a47f9f0eb48",
        server_random: "c0530a4db134d6e0b414ac5f65c542f2eba287b34e61c8032cd861bf978ef2ad",
        master: "6116f70ee944580ecc993b9bb183b573c208ec5073c53e3cf28e78939677b18999c4c0c795ce44f1a7d3da81fa2eea90",
        keys: "f1bdf727e8d8d84bcd42f4506762c3b1061ac35e29b010180b4ee5cb058f363ca9cf0e93673b71fcfe1b7b4c925a29beacd8027b41eea37e7461f0f2febb588d8ecc3fb7d3165c1b3f7105ad2a17e8b2df30523341c04f36a563fc4cb17a4a449fd75cb57f6ff67eb84bef49aa93d2be5fcbdb83cf2f6e05f0645d2ea0db94ff",
    },
];
const CAVP_SHA384: [CavpCase; 10] = [
    CavpCase {
        premaster: "a5e2642633f5b8c81ad3fe0c2fe3a8e5ef806b06121dd10df4bb0fe857bfdcf522558e05d2682c9a80c741a3aab1716f",
        client_hello: "abe4bf5527429ac8eb13574d2709e8012bd1a113c6d3b1d3aa2c3840518778ac",
        server_hello: "cb6e0b3eb02976b6466dfa9651c2919414f1648fd3a7838d02153e5bd39535b6",
        client_random: "954b5fe1849c2ede177438261f099a2fcd884d001b9fe1de754364b1f6a6dd8e",
        server_random: "1b1c8568344a65c30828e7483c0e353e2c68641c9551efae6927d9cd627a107c",
        master: "b4d49bfa87747fe815457bc3da15073d6ac73389e703079a3503c09e14bd559a5b3c7c601c7365f6ea8c68d3d9596827",
        keys: "10fd89ef689c7ef033387b8a8f3e5e8e7c11f680f6bdd71fbac3246a73e98d45d03185dde686e6b2369e4503e9dc5a6d2cee3e2bf2fa3f41d3de57dff3e197c8a9d5f74cc2d277119d894f8584b07a0a5822f0bd68b3433ec6adaf5c9406c5f3ddbb71bbe17ce98f3d4d5893d3179ef369f57aad908e2bf710639100c3ce7e0c",
    },
    CavpCase {
        premaster: "232a3e2a13c1d85a2fb290a63f701f5d3eaa592fa9828ee355c67e7d1aeff2939efe734cb9a860215d6d1733b7b6574f",
        client_hello: "a1c148c1b0ca25075dc7fbcb6521749c4f5ac9bf1b27e5cf0fb4530d29e2c80c",
        server_hello: "0ee8ec33cd65274b0dc34919d944ee2c61343f64ed44189e67e2f4b760c70c79",
        client_random: "dce4c7973f3b0468d944de1870025bcc130e7832fd3fbfcd40ad287b13ee28f9",
        server_random: "c68423e2743b91bf9e2e1078bab5c5c884bd70983e0272343279e41738e943b5",
        master: "2a1d6063b37a458b07746a7b04ed54c9ddeef5f2e488050dfb4b0f38cc5b178e3c20e6a72307efc859bd2e1c24f790c7",
        keys: "de9f2ce42403605743e84e71b2fba535bbb2020e5899d98773c140c27abbfef4b4754ff01ea10e38604ec621f48a4af14715ee81b0ba10bdbebb5104bbc2411004a2962b0e7f5c2ebb27590678510c06cf880f9f529b164e75be0b7481881089944744bc33a0b8fd35d7f7a4f1dcc1bea500919e42aabb7f84d821fb1f018a4b",
    },
    CavpCase {
        premaster: "53190431150c5c4415cfef6a7025e7df33d4dcf0fa6c95b3b4c690eefe667ed28babe6d0da463f5259fb9c66db0f2b4e",
        client_hello: "26758640c585d3590e2294147cdfab2769f0e79bd46e2183d544eeb9cfa3bfa4",
        server_hello: "03f3d8cc3e0b76369d4e6150ed54acbc7f2858abf663ba5cd65a4a790e0fc47a",
        client_random: "890dbe80be36186bee57eb71c3f93715c4f5fdf36bb54c1454f114ca4fbab739",
        server_random: "365453c3dea5d2db96a4013dc74aa512c62c9d00f47e37025a3fda9c975050b6",
        master: "b7afa42cc017bb244746206750f1ade1fa7040e3503eff6eb1c31c040533238aa802cebccf3b21bb030cd8beb9d11720",
        keys: "f5d7e815131466cbb4d111507763d0e624be5637c209df31b2d894d36188c4a2bfe4f7d9c5c98b8884d3714793b980321a9eb27397f0e00d6612a03e37c61f966696597db68397a2e9cc75f2dbdb4da37a41e6664748907b72e161edef71f3f320f2af1db5f4c93a719a56a55681d27fede32bca83e4cdbfd3ec9ef3caf88fd8",
    },
    CavpCase {
        premaster: "5fd2bd73b89a9e0f1360c8c411571271fdf52eb136650a2fdd4adbd56470aab50effcaffbfa763c0811481d3cb474bcd",
        client_hello: "a36f1586a2cd1245345555f66a856b25d05dd7e4629416a795eb78d5c29d0779",
        server_hello: "b74b1a3b54ad68d3d0feb12fa4d14f5cb7ffe886814e977f4d213a88d99b7419",
        client_random: "2a55b61c85cbf66e0e5a6dc54b7b4e695552550121abb1e8ad9b65e335441c94",
        server_random: "163ef353e186f0d3537614ddd1a95563ac701d24cfbd2588e47e36b6a01d9ebd",
        master: "222c037d460c0029884735dba6a4ae01d356c66f3234333ee5d39070f0553d16d1371dd6560e0268a1c96aa3351d65b4",
        keys: "690bef3fc09d99725557eb72d6b1b4386e52b57e2868ce63d6fd0b14edfc7195bbb07e477a1630fc1e5ee7c4a426106a442fbd7d4710d849e5bb4c681a09d4f321af14311bba7bde2e3571f325c07f7e4755df4d8da4df937a9a9e4653fc331076de8a2b4c532d3d46cb959205d68e010c1d4d22c94889940c2827d60481903e",
    },
    CavpCase {
        premaster: "a1bd3bef6a665a38239651fabb9298af8e678b43f0d2c03d798ad83a5c5918ed9a324391b0adcd41d3dd8ea4664146be",
        client_hello: "e8198e79552d43c020676c816ac03132d5306cb718eed80f4a22d18b5b053b07",
        server_hello: "46514b346fa6633353426a5b84d2d69a8fa24e84f24932377a83ee47a9fe3280",
        client_random: "91d1a103770a68cd4318a38ff7f53ec76019dad95e29dfc3b30cce83cc1611d0",
        server_random: "2a7eec98be7ffd77e6dfc17f16cfe3c66e59952ff5aa03c33a25ac5adf7f8337",
        master: "2c83548b60308b13d91b701992c36ac91f4b4aa9a23daa26cd5df1faeda39a43cc8bcc4a1faeecdc29490c2ea4534246",
        keys: "9a2d8422e831490312f2c635c91ac647e31a14723ae6b53821c8b41497501a7d3a71f3b44d33b7bb7522116e1e3dc75c72a8ab1be8d349101e2e499fe9ec2037530756e80b14d2635968dfa08160ddcb95dfd56aacd1e70f5c7090d6423ab1e345b01a221680d3f061bc42cc1b06c73ad1776578b5a0719d5fee6b7492facad3",
    },
    CavpCase {
        premaster: "7542dbaa360b6a5ff065c49b7df16c066c7dda5f772e9f585d974c44c7202b7cc86e63f98ab216f2e2f859e568cdb537",
        client_hello: "bf85279500b15e2523a72a304555e76df0ecf32fb2a51436e269bc7e2b98d8a4",
        server_hello: "a9cfced959dd5987e1c486531382557dc86bd92846afa953423290cce9183c1a",
        client_random: "7b4a83403c146f8e882ac5854f5d3a47f009e06bef2d1b989fb90bdefd680bea",
        server_random: "79a061996f425e855f252469bcd491603da54db46d00375ba4bc09c242385d41",
        master: "1e955c7a95d51de842c4ff2b781c61ed82591184d99ffe34445724c108f6f5fb4858567ae4df269cb72cde7e8a50eacb",
        keys: "1bbbb599960f4bcdc3117ec8b1903ab6d67767e689e30fd4ed2a75a3bf91cfe084acf62130694299c2610b3781db924de3a94e218d088f75b5be7ee5e94bafed095b3932870c645b22cfaef05b1ca0ad5926e90e00e8a60de0f63362220f6a4f8e3877cce1df266a0aaa509c7d44ac1adba8343a2c505939df0f8ea29e240514",
    },
    CavpCase {
        premaster: "a607605f90a7edbd969f3238ad02ed28c784e49ccf7048aee3c8669675bedb6bff99e704ef42c0c3ddec32f2ff2fbef7",
        client_hello: "27b3040ff8e4ded8cb7b1ca21d51a7d29027810ad5ea60af979d8169a5243676",
        server_hello: "a449f0291f22f0029ebe396a275cf651552c9391a316b0ee6a12f51b19ca9470",
        client_random: "13b2ab4b0f01e0de9ab945507427cfb349ae189af9b72b06ec835b0abf959980",
        server_random: "8ff18d029feced5e26bb8c03c78a8d9a353ba5b0da13d7b161c7a4562312cb85",
        master: "07da3584b6c0fa30c10a0ccc8d37df7dab93d02525d2e2579e13375e841755323cdc82be3b795d19f62f84d9ab6870aa",
        keys: "eecfeab44920a337b6f3711626ce799efd875e0ebdb6e20e4d0776730df0adaccf35d2fca4015fed549113eee7905fe06aaa845809cb1f0102427db95cb59c466fc3940290868248a321faed282564be1e16d232ea2b1e63400727d71599ba4fa4eb588776c1500aa6ffc21837e9048cda14fada2c512e520d48dcb756a4769d",
    },
    CavpCase {
        premaster: "cfc29604bf3a83ba2c1d67a99e42aafee4a0e6b34dc422b464836216424c3c8c9f7f32936c196466e1e8c0a3ea5d6ce3",
        client_hello: "f25141f8c03541d8940c4a0817cbc81dc0d28a38e5a25d45ea9abc545ef947d9",
        server_hello: "3dd25732e752dd768d326d1b87d02674b123a7a87b404647d9002a9aa8584da9",
        client_random: "fa6299bf8c16803821a306b64c57ba96596741e17c8a585428abe9d2c96df218",
        server_random: "9a9dac4bef0868de4765d6ecf4a10be15e20ed5142f098c2a2db1f72852e245b",
        master: "833732f5bbc08bbf30aa2fdd718f61779a37588f5c38c473be7d8dd051f8ca19d4c6c59b8e8ae1e410203a7379158b5e",
        keys: "6ad08f854b76332111708b13fb404fb277319dfd1d5b0bc91a5d96cde8742c6a197d06c2118285532d5b78c0a9c9ad49e6cd77031719a56a5d4a737b7895c308956054d6ec6ae9c1690ea76f7b152f5e8cde2e37c8bd35bbd99a20f2efaf32d72e8f96fbbf3171915f8852d850168c8d9da6f19efdf4db4b925b4458b43c0ba3",
    },
    CavpCase {
        premaster: "8fc210c4e5f4f01b6e3bb798ad4f0f6ce17c5c72d2ce6772dc32a53612914abcc4bf44f72d8e60c3e69ba5a79dd78aba",
        client_hello: "8622da6c4e381831e1212cded17f276d3d99e144df210497a770ac9354f7637c",
        server_hello: "2178817eaacdddc8e8118314b2e9e796615d484c5422d44b1b03ffffc7ac95ff",
        client_random: "4fe5f6ba8907b83ba112b5b7d74ecb8c158f1ce399695fa7958fa3886f0de6e5",
        server_random: "e731411bf8c46ae8046cfb9d6e72503d25c29862b114a77f425b7a614a5caf50",
        master: "bf8555fec19d011d6cb9a303ea08cc3eb25a01141bde6d48e48e9330478150fb17b9ce15bbffe5e5c8b1405fee9929ce",
        keys: "6f2d727dee47d204a0150b677b8d727aec67f4c502bf0594e3720cabc67ed9114f8e33b44003ab2fa13a7c62b58c60688dfe4292bb076ed7fabacb925b6cae2f797b76884b043cb8e6512ea1cb209104e20a2874d1dd6da76fa53f0fc1f1b1f5207db278815eaee9263bc9adbca9612161e62c69060d0bcefde13d01657e055d",
    },
    CavpCase {
        premaster: "0c2a831bf5ad7241cd0078b4a2f5f7f394c211bbd164f4173408950ff771dca25bd3f880659a40f52780766177cdd527",
        client_hello: "24e8fc68268c290c576964fc66a84f67cc09e1ec0b8ca33b9afffcc8d6697e00",
        server_hello: "8209fee2e397f5d434f63234bbcee5aa286dbccad60c8c3df3eb56bf57d5479d",
        client_random: "fe9683162fc11a164e0c14a04318300a8dba2bc688faae9c170eea931dcc653d",
        server_random: "66acd138ec6173800bef5f21b0208e77228f43a63654b39a9df3d68b6dca4e01",
        master: "173e2c37da2b463df5b591860d2442b6c0c5d07bac56147631576e51ba242a5a59e6dabba431ac22e9cfc2dd41aab7af",
        keys: "222f8b7c10c0f486a344f5ec7e0acc0612accfb2e9f2d944cdc5e37b76fd687c7996e942e15ac072a643750ef8a642e84bc35b7414045d9e814cd9e4ee7379d502410289cbab11a68a706acb4ceb959c1d07f3cae1702a872a5a2ac5b54f3ea022e5c7841c3e6f8c5af2007fe3f903ba5f2849a52405182edc5e610149e30a28",
    },
];

#[test]
fn published_cavp_master_secrets_prfs_and_aead_key_blocks() -> Result<(), Error> {
    for case in &CAVP_SHA256 {
        cavp::<Sha256>(case)?;
    }
    for case in &CAVP_SHA384 {
        cavp::<Sha384>(case)?;
    }
    Ok(())
}

// NIST ACVP-Server gen-val/json-files/TLS-v1.2-KDF-RFC7627/internalProjection.json.
// SHA2-256 and SHA2-384 groups with 512-bit and 1024-bit key blocks.
#[test]
fn published_acvp_extended_master_secrets() -> Result<(), Error> {
    assert_eq!(tls12::extended_master_secret::<Sha256>(&hex("75BF0F2B5C2058813C4BF66EAE416C57CC05B7F7D631BC2400FE4372B2271C8D94947B0E380387D3B4DAC40F269DEB9D")?, &hex("15D4A2221A31EBD09626E539A1E136811BBD039353019DEC59948B3C1865BCD8")?)?.as_ref(), hex("4EC38663D2CEFE30EDA0F30957649953A5437D37CDBC409408DA44F30BD8D9F280E07EE55233AFA69E1C90D8A24239E3")?);
    assert_eq!(tls12::extended_master_secret::<Sha384>(&hex("FD4D86F4DF8B6A9128094E17342F52F27980824041F37979E4629E1BEA18EFA2F21A92D697C631840969AA47C3E0BFA0")?, &hex("68703B041BD72D01CEAD43CE6F47F52BF3F08313B059F0E554DBE66384A44CB001C828B7CE49FB5C015024CC3CB4D1FA")?)?.as_ref(), hex("9896D185855AFE89B7E8ACA2FA2E9AFCD506001AE4CD8053C04FCC0130D538C5ADEADA744F14DEBB8DE08F8D64081218")?);
    assert_eq!(tls12::extended_master_secret::<Sha256>(&hex("5435419F9E7DAF17B023FCBB4C7B5121BE00330ED2C0796D9F952514D739B3687BBB73441C3518F544371EC359DC4352")?, &hex("2BFFF6A764C088906CBF6FF8F3FA7617C135655E4AEB3DAE2D6575A64A3F33C0")?)?.as_ref(), hex("80DB6CDFF2EEF66118DCC1391B3D47F2B0F531BC3F4115C19212AEBDA2433CA2F9EDB122610A112657B93EBBDC9E282F")?);
    assert_eq!(tls12::extended_master_secret::<Sha384>(&hex("6F06FDC0897B5239950CCABD05879FE18494F4B8C070EC5DFBCF86B35D67F00C8ED640F172C9ADFAC930896EB009CE09")?, &hex("C97C8A76AF0603A80A8308D7932900E55F3B450A6024D1E441D1D0B95290441905106F1981530EFF83F7D7008B1D2496")?)?.as_ref(), hex("BEEE798A6EFA76673D918BD05CF9134A90E3720451D2312BED15393892C11D96131F02A796400FC01056511D60568F19")?);
    Ok(())
}

#[test]
fn fixed_length_inputs_reject_truncation_and_extension() -> Result<(), Error> {
    for length in [0, 31, 33] {
        let random = vec![0; length];
        assert!(matches!(
            tls12::master_secret::<Sha256>(&[], &random, &[0; 32]),
            Err(Error::Length)
        ));
        assert!(matches!(
            tls12::master_secret::<Sha256>(&[], &[0; 32], &random),
            Err(Error::Length)
        ));
        assert!(matches!(
            tls12::key_block::<Sha256, 16, 4>(&[0; 48], &random, &[0; 32]),
            Err(Error::Length)
        ));
        assert!(matches!(
            tls12::key_block::<Sha256, 16, 4>(&[0; 48], &[0; 32], &random),
            Err(Error::Length)
        ));
        assert!(matches!(
            tls12::extended_master_secret::<Sha256>(&[], &random),
            Err(Error::Length)
        ));
        assert!(matches!(
            tls12::verify_data::<Sha256>(&[0; 48], b"client finished", &random),
            Err(Error::Length)
        ));
    }
    for length in [0, 47, 49] {
        let master = vec![0; length];
        assert!(matches!(
            tls12::key_block::<Sha384, 32, 12>(&master, &[0; 32], &[0; 32]),
            Err(Error::Length)
        ));
        assert!(matches!(
            tls12::verify_data::<Sha384>(&master, b"server finished", &[0; 48]),
            Err(Error::Length)
        ));
        assert!(matches!(
            tls12::extended_master_secret::<Sha384>(&[], &master),
            Err(Error::Length)
        ));
    }
    assert!(matches!(
        tls12::key_block::<Sha256, 15, 4>(&[0; 48], &[0; 32], &[0; 32]),
        Err(Error::Length)
    ));
    assert!(matches!(
        tls12::key_block::<Sha256, 16, 13>(&[0; 48], &[0; 32], &[0; 32]),
        Err(Error::Length)
    ));
    assert!(matches!(
        tls12::verify_data::<Sha256>(&[0; 48], &[], &[0; 32]),
        Err(Error::Length)
    ));
    tls12::prf::<Sha256>(&[], &[], [&[], &[]], &mut [])?;
    Ok(())
}

fn finished_domains<H: IncrementalHash>() -> Result<(), Error> {
    for seed in 0..=u8::MAX {
        let master = [seed; 48];
        let transcript = vec![0; H::OUT];
        let client = tls12::verify_data::<H>(&master, b"client finished", &transcript)?;
        let server = tls12::verify_data::<H>(&master, b"server finished", &transcript)?;
        assert_ne!(client, server);
        let changed = vec![1; H::OUT];
        assert_ne!(
            client,
            tls12::verify_data::<H>(&master, b"client finished", &changed)?
        );
    }
    Ok(())
}

#[test]
fn finished_authentication_binds_the_sender_and_transcript() -> Result<(), Error> {
    finished_domains::<Sha256>()?;
    finished_domains::<Sha384>()?;
    Ok(())
}
