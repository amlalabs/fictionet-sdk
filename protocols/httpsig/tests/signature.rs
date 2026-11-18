//! Signature field validation and canonical signature bases.

use fictionet_proto_httpsig::sf::{FieldKind, Node, Span};
use fictionet_proto_httpsig::signature::{
    AAuthProfile, Context, Error, Field, Fields, Message, Request, Response, parse_signature,
    parse_signature_input, write_signature,
};

#[derive(Default)]
struct Fixture {
    bytes: Vec<u8>,
    fields: Vec<Field>,
}

impl Fixture {
    fn append(&mut self, value: &[u8]) -> Span {
        let start = self.bytes.len();
        self.bytes.extend_from_slice(value);
        Span {
            start,
            end: self.bytes.len(),
        }
    }

    fn field(&mut self, name: &[u8], value: &[u8], structured: Option<FieldKind>) {
        let name = self.append(name);
        let value = self.append(value);
        self.fields.push(Field {
            name,
            value,
            structured,
        });
    }

    fn request(&mut self) -> Request {
        Request {
            method: self.append(b"POST"),
            target_uri: self.append(b"https://example.com/foo?param=Value&Pet=dog"),
            authority: self.append(b"EXAMPLE.com:443"),
            scheme: self.append(b"HTTPS"),
            request_target: self.append(b"/foo?param=Value&Pet=dog"),
            path: self.append(b"/foo"),
            query: self.append(b"param=Value&Pet=dog"),
            fields: Fields {
                headers: Span {
                    start: 0,
                    end: self.fields.len(),
                },
                trailers: Span::EMPTY,
            },
        }
    }

    fn context(&self, message: Message) -> Context<'_> {
        Context {
            bytes: &self.bytes,
            fields: &self.fields,
            message,
        }
    }
}

fn base<'a>(input: &[u8], context: Context<'_>, out: &'a mut [u8]) -> Result<&'a [u8], Error> {
    let mut input_nodes = [Node::EMPTY; 100];
    let mut scratch_nodes = [Node::EMPTY; 50];
    let mut scratch_bytes = [0; 512];
    let inputs = parse_signature_input(input, &mut input_nodes)?;
    let count =
        inputs
            .get(b"sig")?
            .write_base(context, &mut scratch_bytes, &mut scratch_nodes, out)?;
    Ok(&out[..count])
}

#[test]
fn full_coverage_rfc_example() {
    let digest = b"sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+TaPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:";
    let mut fixture = Fixture::default();
    fixture.field(b"Date", b"Tue, 20 Apr 2021 02:07:55 GMT", None);
    fixture.field(b"Content-Type", b"application/json", None);
    fixture.field(b"Content-Digest", digest, Some(FieldKind::Dictionary));
    fixture.field(b"Content-Length", b"18", None);
    let request = fixture.request();
    let mut out = [0; 1024];
    let input = b"sig=(\"date\" \"@method\" \"@path\" \"@query\" \"@authority\" \"content-type\" \"content-digest\" \"content-length\");created=1618884473;keyid=\"test-key-rsa-pss\"";
    let signature_base = base(input, fixture.context(Message::Request(request)), &mut out).unwrap();
    assert_eq!(
        signature_base,
        b"\"date\": Tue, 20 Apr 2021 02:07:55 GMT\n\
          \"@method\": POST\n\
          \"@path\": /foo\n\
          \"@query\": ?param=Value&Pet=dog\n\
          \"@authority\": example.com\n\
          \"content-type\": application/json\n\
          \"content-digest\": sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+TaPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:\n\
          \"content-length\": 18\n\
          \"@signature-params\": (\"date\" \"@method\" \"@path\" \"@query\" \"@authority\" \"content-type\" \"content-digest\" \"content-length\");created=1618884473;keyid=\"test-key-rsa-pss\""
    );
}

#[test]
fn structured_binary_and_request_context() {
    let mut fixture = Fixture::default();
    fixture.field(
        b"Example-Dict",
        b" a=1,  b=2;x=1;y=2",
        Some(FieldKind::Dictionary),
    );
    fixture.field(
        b"Example-Dict",
        b" c=(a   b  c), d",
        Some(FieldKind::Dictionary),
    );
    fixture.field(b"Example-Header", b" value, with, lots   ", None);
    fixture.field(b"example-header", b"of, commas", None);
    let request = fixture.request();
    fixture.field(b"summary", b" \tTab\r\n \tFolded \t", None);
    let response = Response {
        request: Some(request),
        status: 503,
        fields: Fields {
            headers: Span::EMPTY,
            trailers: Span { start: 4, end: 5 },
        },
    };
    let metadata = b"sig=(\"@status\" \"@path\";req \"example-dict\";sf;req \"example-dict\";req;key=\"d\" \"example-header\";bs;req \"summary\";tr)";
    let mut out = [0; 512];
    assert_eq!(
        base(metadata, fixture.context(Message::Response(response)), &mut out),
        Ok(b"\"@status\": 503\n\
           \"@path\";req: /foo\n\
           \"example-dict\";sf;req: a=1, b=2;x=1;y=2, c=(a b c), d\n\
           \"example-dict\";req;key=\"d\": ?1\n\
           \"example-header\";bs;req: :dmFsdWUsIHdpdGgsIGxvdHM=:, :b2YsIGNvbW1hcw==:\n\
           \"summary\";tr: Tab Folded\n\
           \"@signature-params\": (\"@status\" \"@path\";req \"example-dict\";sf;req \"example-dict\";req;key=\"d\" \"example-header\";bs;req \"summary\";tr)".as_slice())
    );
}

#[test]
fn query_values_and_duplicate_names() {
    let mut fixture = Fixture::default();
    let mut request = fixture.request();
    request.query = fixture.append(
        b"var=this%20is%0Amultiline&bar=with+plus&fa%C3%A7ade%22%3A%20=something&qux&bad=%E2%82",
    );
    let input = b"sig=(\"@query-param\";name=\"var\" \"@query-param\";name=\"bar\" \"@query-param\";name=\"fa%C3%A7ade%22%3A%20\" \"@query-param\";name=\"qux\" \"@query-param\";name=\"bad\")";
    let mut out = [0; 512];
    assert_eq!(
        base(input, fixture.context(Message::Request(request)), &mut out),
        Ok(b"\"@query-param\";name=\"var\": this%20is%0Amultiline\n\
           \"@query-param\";name=\"bar\": with%20plus\n\
           \"@query-param\";name=\"fa%C3%A7ade%22%3A%20\": something\n\
           \"@query-param\";name=\"qux\": \n\
           \"@query-param\";name=\"bad\": %EF%BF%BD\n\
           \"@signature-params\": (\"@query-param\";name=\"var\" \"@query-param\";name=\"bar\" \"@query-param\";name=\"fa%C3%A7ade%22%3A%20\" \"@query-param\";name=\"qux\" \"@query-param\";name=\"bad\")".as_slice())
    );
    request.query = fixture.append(b"name=one&na%6De=two");
    let result = base(
        b"sig=(\"@query-param\";name=\"name\")",
        fixture.context(Message::Request(request)),
        &mut out,
    );
    assert_eq!(result, Err(Error::Duplicate));
}

#[test]
fn query_utf8_restarts_at_the_first_invalid_continuation() {
    let mut fixture = Fixture::default();
    let mut request = fixture.request();
    request.query = fixture.append(b"query=%ED%A0%80A%E2%82x%F0%9F%92%A9");
    let input = b"sig=(\"@query-param\";name=\"query\")";
    let mut out = [0; 256];
    assert_eq!(
        base(input, fixture.context(Message::Request(request)), &mut out),
        Ok(b"\"@query-param\";name=\"query\": %EF%BF%BD%EF%BF%BD%EF%BF%BDA%EF%BF%BDx%F0%9F%92%A9\n\
             \"@signature-params\": (\"@query-param\";name=\"query\")".as_slice())
    );
}

#[test]
fn signature_codec_pairs_values_by_label() {
    let mut nodes = [Node::EMPTY; 12];
    let signatures = parse_signature(b"sig1=:AQID:, sig2=://4=:", &mut nodes).unwrap();
    let mut out = [0; 40];
    let len = signatures.get(b"sig2", &mut out).unwrap();
    assert_eq!(&out[..len], &[255, 254]);
    assert_eq!(signatures.get(b"missing", &mut out), Err(Error::Missing));
    assert_eq!(signatures.get(b"sig1", &mut out[..2]), Err(Error::Capacity));
    let len = signatures.write(&mut out).unwrap();
    assert_eq!(&out[..len], b"sig1=:AQID:, sig2=://4=:");
    let mut input_nodes = [Node::EMPTY; 12];
    let reverse = parse_signature_input(b"sig2=(), sig1=()", &mut input_nodes).unwrap();
    assert_eq!(reverse.validate_labels(&signatures), Ok(()));
    let missing = parse_signature_input(b"sig1=()", &mut input_nodes).unwrap();
    assert_eq!(missing.validate_labels(&signatures), Err(Error::Missing));
    let extra = parse_signature_input(b"sig1=(), sig2=(), sig3=()", &mut input_nodes).unwrap();
    assert_eq!(extra.validate_labels(&signatures), Err(Error::Missing));
    let len = write_signature(b"sig", &[0, 1], &mut out).unwrap();
    assert_eq!(&out[..len], b"sig=:AAE=:");
    assert!(parse_signature(b"sig=:AQID:, sig=://4=:", &mut nodes).is_err());
    assert!(parse_signature(b"sig=:AQID:;tag=\"x\"", &mut nodes).is_err());
    assert_eq!(
        write_signature(b"Sig", &[0, 1], &mut out),
        Err(Error::Invalid)
    );
}

#[test]
fn profile_and_malformed_components() {
    let mut nodes = [Node::EMPTY; 32];
    let raw = b"a=(\"@method\" \"@authority\" \"@path\" \"signature-key\" \"content-digest\"), b=(\"@method\" \"@authority\" \"@path\" \"signature-key\" \"authorization\"), c=(\"@method\" \"@authority\" \"@path\" \"signature-key\" \"content-digest\" \"content-type\")";
    let input = parse_signature_input(raw, &mut nodes).unwrap();
    let mut out = [0; 256];
    let len = input.write(&mut out).unwrap();
    assert_eq!(&out[..len], raw);
    let partial = input.get(b"a").unwrap();
    assert_eq!(partial.validate_aauth(AAuthProfile::Common), Ok(()));
    assert_eq!(
        partial.validate_aauth(AAuthProfile::ResourceWithContentDigest),
        Ok(())
    );
    assert_eq!(
        partial.validate_aauth(AAuthProfile::EndpointWithBody),
        Err(Error::Missing)
    );
    assert_eq!(
        input
            .get(b"b")
            .unwrap()
            .validate_aauth(AAuthProfile::ResourceWithAuthorization),
        Ok(())
    );
    assert_eq!(
        input
            .get(b"c")
            .unwrap()
            .validate_aauth(AAuthProfile::EndpointWithBody),
        Ok(())
    );
    assert!(parse_signature_input(b"a=(), a=()", &mut nodes).is_err());
    assert!(parse_signature_input(b"a=(\"date\";bs;req \"date\";req;bs)", &mut nodes).is_err());
    assert!(parse_signature_input(b"a=(\"@signature-params\")", &mut nodes).is_err());
    assert!(parse_signature_input(b"a=(\"example-dict\";bs;key=\"x\")", &mut nodes).is_err());
    assert!(matches!(
        parse_signature_input(
            b"a=(\"example-dict\";key=\"x\" \"example-dict\";sf;key=\"x\")",
            &mut nodes,
        ),
        Err(Error::Duplicate)
    ));
    assert!(parse_signature_input(b"a=(\"@query-param\")", &mut nodes).is_err());
    assert!(parse_signature_input(b"a=();created=\"yesterday\"", &mut nodes).is_err());
    let mut fixture = Fixture::default();
    let request = fixture.request();
    let context = fixture.context(Message::Request(request));
    assert_eq!(
        base(b"sig=(\"@path\";req)", context, &mut out,),
        Err(Error::Invalid)
    );
    assert_eq!(
        base(b"sig=()", context, &mut out[..0]),
        Err(Error::Capacity)
    );
}

#[test]
fn aauth_base_binds_effective_values_and_ignores_uncovered_fields() {
    let mut fixture = Fixture::default();
    fixture.field(
        b"Signature-Key",
        b"sig=jwt;jwt=\"key-token\"",
        Some(FieldKind::Dictionary),
    );
    fixture.field(
        b"Content-Digest",
        b"sha-256=:AQID:",
        Some(FieldKind::Dictionary),
    );
    let mut request = fixture.request();
    let input = b"sig=(\"@method\" \"@authority\" \"@path\" \"signature-key\" \"content-digest\");created=1730217600";
    let mut out = [0; 256];
    let mut other = [0; 256];
    let original = base(input, fixture.context(Message::Request(request)), &mut out).unwrap();
    let original_digest = fixture.fields[1].value;
    fixture.fields[1].value = fixture.append(b"sha-256=:BAUG:");
    fixture.field(b"Accept", b"application/json", None);
    request.fields.headers.end = fixture.fields.len();
    let tampered = base(
        input,
        fixture.context(Message::Request(request)),
        &mut other,
    )
    .unwrap();
    assert_ne!(original, tampered);
    fixture.fields[1].value = original_digest;
    let unsigned = base(
        input,
        fixture.context(Message::Request(request)),
        &mut other,
    )
    .unwrap();
    assert_eq!(original, unsigned);
}
