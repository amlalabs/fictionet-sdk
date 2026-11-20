//! RFC 9421 Signature-Input, Signature, and signature-base processing.

use crate::sf::{self, Bare, FieldKind, NONE, Node, Span, Truth, Value};

/// A signature field could not be parsed, serialized, or resolved.
#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    /// The syntax, component parameters, or message value is invalid.
    Invalid,
    /// A label, covered component, or selected query parameter occurs more than once.
    Duplicate,
    /// A required label, component, or related request is unavailable.
    Missing,
    /// A caller-provided output or scratch buffer is too small.
    Capacity,
}

impl From<sf::Error> for Error {
    fn from(error: sf::Error) -> Self {
        match error {
            sf::Error::Capacity => Self::Capacity,
            sf::Error::Syntax => Self::Invalid,
        }
    }
}

/// A header or trailer in wire order.
pub struct Field {
    /// Case-insensitive HTTP field name.
    pub name: Span,
    /// Field value, after HTTP transport decoding.
    pub value: Span,
    /// Application-known Structured Field type, if any.
    pub structured: Option<FieldKind>,
}

/// The fields and trailers of one message.
#[derive(Clone, Copy)]
pub struct Fields {
    /// Range of header fields in the supplied field array.
    pub headers: Span,
    /// Range of trailer fields in the supplied field array.
    pub trailers: Span,
}

/// HTTP request components extracted by the HTTP transport adapter.
#[derive(Clone, Copy)]
pub struct Request {
    /// Case-sensitive HTTP method.
    pub method: Span,
    /// Complete target URI assembled using the HTTP version's target rules.
    pub target_uri: Span,
    /// Host and optional port from the target URI.
    pub authority: Span,
    /// Scheme from the target URI.
    pub scheme: Span,
    /// Exact HTTP/1.1 request target or the adapter's equivalent.
    pub request_target: Span,
    /// Target URI path, before percent decoding.
    pub path: Span,
    /// Target URI query without the leading question mark, before decoding.
    pub query: Span,
    /// HTTP header and trailer fields.
    pub fields: Fields,
}

/// HTTP response components extracted by the HTTP transport adapter.
#[derive(Clone, Copy)]
pub struct Response {
    /// Three-digit HTTP status.
    pub status: u16,
    /// HTTP header and trailer fields.
    pub fields: Fields,
    /// Request that prompted this response, when available.
    pub request: Option<Request>,
}

/// Target message for a signature.
#[derive(Clone, Copy)]
pub enum Message {
    /// Sign or verify an HTTP request.
    Request(Request),
    /// Sign or verify an HTTP response.
    Response(Response),
}

/// HTTP adapter storage for a signature target and its associated request.
/// All spans in the target refer to these byte and field arrays.
#[derive(Clone, Copy)]
pub struct Context<'a> {
    /// Bytes containing component and field data.
    pub bytes: &'a [u8],
    /// Header and trailer field descriptors.
    pub fields: &'a [Field],
    /// Target with spans into the associated arrays.
    pub message: Message,
}

struct Scratch<'a> {
    bytes: &'a mut [u8],
    nodes: &'a mut [Node],
}

/// Parsed Signature-Input dictionary and its source bytes.
pub struct SignatureInputs<'a> {
    input: &'a [u8],
    nodes: &'a [Node],
}

/// One labeled Signature-Input member.
pub struct SignatureInput<'a> {
    input: &'a [u8],
    nodes: &'a [Node],
    index: usize,
}

/// Parsed Signature dictionary and its source bytes.
pub struct Signatures<'a> {
    input: &'a [u8],
    nodes: &'a [Node],
}

/// `AAuth` request coverage required by the endpoint.
#[derive(Clone, Copy)]
pub enum AAuthProfile {
    /// The common required coverage.
    Common,
    /// A body-bearing PS or AS request, or any revocation request.
    EndpointWithBody,
    /// Resource requiring Content-Digest in addition to common coverage.
    ResourceWithContentDigest,
    /// Resource example also covering the Authorization header.
    ResourceWithAuthorization,
}

#[derive(Clone, Copy)]
struct Component {
    name: Span,
    flags: u8,
    argument: Span,
}

#[derive(Clone, Copy)]
enum Derived {
    Field,
    Unknown,
    Method,
    Uri,
    Authority,
    Scheme,
    Target,
    Path,
    Query,
    QueryParam,
    Status,
}

const REQ: u8 = 1;
const TR: u8 = 2;
const BS: u8 = 4;
const SF: u8 = 8;
const KEY: u8 = 16;
const NAME: u8 = 32;

mod query;
mod sections;
mod value;

pub use sections::{MessageSignatures, SignatureFieldStorage, SignatureSectionStorage};

/// Parse a combined Signature-Input field value into caller-owned storage.
///
/// Concatenate multiple field lines in their received order with a comma and
/// space, or use [`MessageSignatures::parse`] for a complete message.
///
/// # Errors
///
/// Returns [`Error::Invalid`] for malformed syntax, an empty dictionary,
/// repeated labels, or invalid metadata or identifiers. Returns
/// [`Error::Duplicate`] for repeated covered components or
/// [`Error::Capacity`] if `nodes` fills. An error can leave the arena
/// partially populated.
pub fn parse_signature_input<'a>(
    input: &'a [u8],
    nodes: &'a mut [Node],
) -> Result<SignatureInputs<'a>, Error> {
    let count = sf::parse_unique_dictionary(input, nodes)?;
    let nodes = &nodes[..count];
    let member = nodes[0].children;
    if member == NONE {
        return Err(Error::Invalid);
    }
    validate_inputs(input, nodes, member)?;
    Ok(SignatureInputs { input, nodes })
}

fn validate_inputs(input: &[u8], nodes: &[Node], mut member: usize) -> Result<(), Error> {
    loop {
        if member == NONE {
            return Ok(());
        }
        let entry = &nodes[member];
        if !matches!(entry.value, Value::InnerList) {
            return Err(Error::Invalid);
        }
        validate_metadata(input, nodes, entry.params)?;
        validate_components(input, nodes, entry.children)?;
        member = entry.next;
    }
}

/// Parse a combined Signature field value into caller-owned storage.
///
/// Concatenate multiple field lines in their received order with a comma and
/// space, or use [`MessageSignatures::parse`] for a complete message.
///
/// # Errors
///
/// Returns [`Error::Invalid`] for malformed syntax, an empty dictionary,
/// repeated labels, or a member other than a Byte Sequence without
/// parameters. Returns [`Error::Capacity`] if `nodes` fills. An error can
/// leave the arena partially populated.
pub fn parse_signature<'a>(
    input: &'a [u8],
    nodes: &'a mut [Node],
) -> Result<Signatures<'a>, Error> {
    let count = sf::parse_unique_dictionary(input, nodes)?;
    let nodes = &nodes[..count];
    let member = nodes[0].children;
    if member == NONE {
        return Err(Error::Invalid);
    }
    validate_signatures(nodes, member)?;
    Ok(Signatures { input, nodes })
}

const fn validate_signatures(nodes: &[Node], mut member: usize) -> Result<(), Error> {
    loop {
        if member == NONE {
            return Ok(());
        }
        let entry = &nodes[member];
        // RFC 9421 §4.2 requires a Byte Sequence and defines no parameters; it
        // does not make their presence an error (RFC 9651 §2.3).
        if !matches!(entry.value, Value::Item(Bare::Bytes(_))) {
            return Err(Error::Invalid);
        }
        member = entry.next;
    }
}

impl<'a> SignatureInputs<'a> {
    /// Select a signature's metadata and ordered component identifiers.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Missing`] if the label is absent.
    pub fn get(&self, label: &[u8]) -> Result<SignatureInput<'a>, Error> {
        let index = lookup(self.input, self.nodes, label)?;
        Ok(SignatureInput {
            input: self.input,
            nodes: self.nodes,
            index,
        })
    }

    /// Write the canonical Signature-Input field value.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Capacity`] if the serialization does not fit.
    /// The output can contain a partial field value on error.
    pub fn write(&self, out: &mut [u8]) -> Result<usize, Error> {
        Ok(sf::write_node(self.input, self.nodes, 0, out)?)
    }

    /// Require exactly the same labels in Signature-Input and Signature.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Missing`] if either field has an unmatched label.
    pub fn validate_labels(&self, signatures: &Signatures<'_>) -> Result<(), Error> {
        require_labels(self.input, self.nodes, signatures.input, signatures.nodes)?;
        require_labels(signatures.input, signatures.nodes, self.input, self.nodes)
    }
}

fn require_labels(
    input: &[u8],
    nodes: &[Node],
    other_input: &[u8],
    other_nodes: &[Node],
) -> Result<(), Error> {
    let mut member = nodes[0].children;
    while member != NONE {
        let label = span(input, nodes[member].key);
        lookup(other_input, other_nodes, label)?;
        member = nodes[member].next;
    }
    Ok(())
}

impl Signatures<'_> {
    /// Copy the signature bytes for the specified label into the output.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Missing`] if the label is absent or [`Error::Capacity`]
    /// if the decoded signature does not fit. A capacity error can leave
    /// part of the signature in `out`.
    pub fn get(&self, label: &[u8], out: &mut [u8]) -> Result<usize, Error> {
        let index = lookup(self.input, self.nodes, label)?;
        let value = self.nodes[index].value;
        let Value::Item(bare) = value else {
            return Err(Error::Invalid);
        };
        Ok(sf::decode_payload(self.input, bare, out)?)
    }

    /// Write the canonical Signature field value.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Capacity`] if the serialization does not fit.
    /// The output can contain a partial field value on error.
    pub fn write(&self, out: &mut [u8]) -> Result<usize, Error> {
        Ok(sf::write_node(self.input, self.nodes, 0, out)?)
    }
}

/// Write a Signature field value containing one label and signature.
///
/// # Errors
///
/// Returns [`Error::Invalid`] if the label is empty or violates the
/// Structured Field key grammar. Returns [`Error::Capacity`] if the field
/// value does not fit. A capacity error can leave a partial field in `out`.
pub fn write_signature(label: &[u8], bytes: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    if label.is_empty() {
        return Err(Error::Invalid);
    }
    if !valid_key(label) {
        return Err(Error::Invalid);
    }
    let mut pos = 0;
    append(out, &mut pos, label)?;
    append(out, &mut pos, b"=")?;
    Ok(pos + sf::write_bytes(bytes, &mut out[pos..])?)
}

const fn valid_key(key: &[u8]) -> bool {
    let first = key[0];
    if !matches!(first, b'a'..=b'z' | b'*') {
        return false;
    }
    let mut index = 1;
    while index < key.len() {
        let b = key[index];
        if !matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'_' | b'-' | b'.' | b'*') {
            return false;
        }
        index += 1;
    }
    true
}

fn lookup(input: &[u8], nodes: &[Node], label: &[u8]) -> Result<usize, Error> {
    let mut member = nodes[0].children;
    while member != NONE {
        if equal(span(input, nodes[member].key), label) {
            return Ok(member);
        }
        member = nodes[member].next;
    }
    Err(Error::Missing)
}

fn validate_metadata(input: &[u8], nodes: &[Node], mut param: usize) -> Result<(), Error> {
    while param != NONE {
        let entry = &nodes[param];
        let key = span(input, entry.key);
        validate_metadata_value(key, entry.value)?;
        param = entry.next;
    }
    Ok(())
}

const fn validate_metadata_value(key: &[u8], value: Value) -> Result<(), Error> {
    let valid = if equal(key, b"created") | equal(key, b"expires") {
        matches!(value, Value::Item(Bare::Integer(_)))
    } else if equal(key, b"nonce") | equal(key, b"alg") | equal(key, b"keyid") | equal(key, b"tag")
    {
        matches!(value, Value::Item(Bare::String(_)))
    } else {
        true
    };
    if !valid {
        return Err(Error::Invalid);
    }
    Ok(())
}

fn validate_components(input: &[u8], nodes: &[Node], first: usize) -> Result<(), Error> {
    let mut index = first;
    while index != NONE {
        let component = parse_component(input, nodes, index)?;
        check_previous(input, nodes, first, index, component)?;
        index = nodes[index].next;
    }
    Ok(())
}

fn check_previous(
    input: &[u8],
    nodes: &[Node],
    mut previous: usize,
    end: usize,
    component: Component,
) -> Result<(), Error> {
    while previous != end {
        let candidate = parse_component(input, nodes, previous)?;
        if same_component(input, candidate, component) {
            return Err(Error::Duplicate);
        }
        previous = nodes[previous].next;
    }
    Ok(())
}

fn same_component(input: &[u8], left: Component, right: Component) -> bool {
    let flag_difference = left.flags ^ right.flags;
    if flag_difference != 0 {
        // Strict serialization cannot distinguish two selections of one key.
        if flag_difference != SF {
            return false;
        }
        if left.flags & KEY == 0 {
            return false;
        }
    }
    if !equal(span(input, left.name), span(input, right.name)) {
        return false;
    }
    equal(span(input, left.argument), span(input, right.argument))
}

fn parse_component(input: &[u8], nodes: &[Node], index: usize) -> Result<Component, Error> {
    let item = &nodes[index];
    let Value::Item(Bare::String(name)) = item.value else {
        return Err(Error::Invalid);
    };
    let mut component = Component {
        name,
        flags: 0,
        argument: Span { start: 0, end: 0 },
    };
    let mut param = item.params;
    loop {
        if param == NONE {
            validate_component(span(input, name), component.flags)?;
            return Ok(component);
        }
        read_component_param(input, &nodes[param], &mut component)?;
        param = nodes[param].next;
    }
}

fn read_component_param(input: &[u8], node: &Node, component: &mut Component) -> Result<(), Error> {
    let flag = component_flag(span(input, node.key));
    if flag == 0 {
        return Err(Error::Invalid);
    }
    if component.flags & flag != 0 {
        return Err(Error::Duplicate);
    }
    match flag {
        KEY | NAME => {
            let Value::Item(Bare::String(argument)) = node.value else {
                return Err(Error::Invalid);
            };
            component.argument = argument;
        }
        _ => {
            if !matches!(node.value, Value::Item(Bare::Boolean(Truth::True))) {
                return Err(Error::Invalid);
            }
        }
    }
    component.flags |= flag;
    Ok(())
}

const fn component_flag(key: &[u8]) -> u8 {
    if equal(key, b"req") {
        REQ
    } else if equal(key, b"tr") {
        TR
    } else if equal(key, b"bs") {
        BS
    } else if equal(key, b"sf") {
        SF
    } else if equal(key, b"key") {
        KEY
    } else if equal(key, b"name") {
        NAME
    } else {
        0
    }
}

const fn validate_component(name: &[u8], flags: u8) -> Result<(), Error> {
    match derived(name) {
        Derived::Method
        | Derived::Uri
        | Derived::Authority
        | Derived::Scheme
        | Derived::Target
        | Derived::Path
        | Derived::Query => require_flags(flags, REQ),
        Derived::QueryParam => {
            if flags & NAME == 0 {
                return Err(Error::Invalid);
            }
            require_flags(flags, REQ | NAME)
        }
        Derived::Status => require_flags(flags, 0),
        Derived::Unknown => Err(Error::Invalid),
        Derived::Field => {
            if !valid_field_name(name) {
                return Err(Error::Invalid);
            }
            if flags & BS != 0 {
                return require_flags(flags, REQ | TR | BS);
            }
            require_flags(flags, REQ | TR | SF | KEY)
        }
    }
}

const fn derived(name: &[u8]) -> Derived {
    if name.is_empty() {
        return Derived::Field;
    }
    if name[0] != b'@' {
        return Derived::Field;
    }
    if equal(name, b"@method") {
        Derived::Method
    } else if equal(name, b"@target-uri") {
        Derived::Uri
    } else if equal(name, b"@authority") {
        Derived::Authority
    } else if equal(name, b"@scheme") {
        Derived::Scheme
    } else if equal(name, b"@request-target") {
        Derived::Target
    } else if equal(name, b"@path") {
        Derived::Path
    } else if equal(name, b"@query") {
        Derived::Query
    } else if equal(name, b"@query-param") {
        Derived::QueryParam
    } else if equal(name, b"@status") {
        Derived::Status
    } else {
        Derived::Unknown
    }
}

const fn require_flags(flags: u8, allowed: u8) -> Result<(), Error> {
    if flags & !allowed != 0 {
        return Err(Error::Invalid);
    }
    Ok(())
}

const fn valid_field_name(name: &[u8]) -> bool {
    if name.is_empty() {
        return false;
    }
    let mut pos = 0;
    while pos < name.len() {
        if !matches!(
            name[pos],
            b'a'..=b'z' | b'0'..=b'9' | b'!' | b'#' | b'$' | b'%' | b'&' | b'\''
                | b'*' | b'+' | b'-' | b'.' | b'^' | b'_' | b'`' | b'|' | b'~'
        ) {
            return false;
        }
        pos += 1;
    }
    true
}

impl SignatureInput<'_> {
    /// Write the covered identifiers and signature metadata as a canonical Inner List.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Capacity`] if the Inner List does not fit.
    /// The output can contain a partial serialization on error.
    pub fn write_parameters(&self, out: &mut [u8]) -> Result<usize, Error> {
        Ok(sf::write_node(self.input, self.nodes, self.index, out)?)
    }

    /// Write the RFC 9421 signature base for this signature and message.
    ///
    /// Returns the length of the signature base in `out`. Byte scratch holds
    /// intermediate Structured Field, binary-wrapped field, and query values.
    /// Node scratch holds parsed Structured Fields. Both scratch slices can
    /// be reused across calls.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Missing`] for unavailable components, Dictionary
    /// members, query parameters, or the originating request.
    /// [`Error::Invalid`] indicates invalid component data or adapter spans,
    /// and [`Error::Duplicate`] indicates a repeated selected query parameter.
    /// [`Error::Capacity`] indicates insufficient output or scratch space.
    /// An error can leave scratch modified and a partial base in `out`.
    pub fn write_base(
        &self,
        context: Context<'_>,
        scratch_bytes: &mut [u8],
        scratch_nodes: &mut [Node],
        out: &mut [u8],
    ) -> Result<usize, Error> {
        let mut scratch = Scratch {
            bytes: scratch_bytes,
            nodes: scratch_nodes,
        };
        write_base(
            self.input,
            self.nodes,
            self.index,
            context,
            &mut scratch,
            out,
        )
    }

    /// Require the draft `AAuth` request profile's covered components.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Missing`] if a required unparameterized identifier is absent.
    pub fn validate_aauth(&self, profile: AAuthProfile) -> Result<(), Error> {
        self.require(b"@method")?;
        self.require(b"@authority")?;
        self.require(b"@path")?;
        self.require(b"signature-key")?;
        match profile {
            AAuthProfile::Common => Ok(()),
            AAuthProfile::EndpointWithBody => {
                self.require(b"content-digest")?;
                self.require(b"content-type")
            }
            AAuthProfile::ResourceWithContentDigest => self.require(b"content-digest"),
            AAuthProfile::ResourceWithAuthorization => self.require(b"authorization"),
        }
    }

    /// Require an unparameterized component such as a resource-declared field.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Missing`] if the required component is absent.
    pub fn require(&self, name: &[u8]) -> Result<(), Error> {
        require(
            self.input,
            self.nodes,
            self.nodes[self.index].children,
            name,
        )
    }
}

fn require(input: &[u8], nodes: &[Node], mut index: usize, name: &[u8]) -> Result<(), Error> {
    while index != NONE {
        let component = parse_component(input, nodes, index)?;
        if component.flags == 0 && equal(span(input, component.name), name) {
            return Ok(());
        }
        index = nodes[index].next;
    }
    Err(Error::Missing)
}

fn write_base(
    input: &[u8],
    nodes: &[Node],
    selected: usize,
    context: Context<'_>,
    scratch: &mut Scratch<'_>,
    out: &mut [u8],
) -> Result<usize, Error> {
    let mut pos = 0;
    let mut index = nodes[selected].children;
    loop {
        if index == NONE {
            append(out, &mut pos, b"\"@signature-params\": ")?;
            return Ok(pos + sf::write_node(input, nodes, selected, &mut out[pos..])?);
        }
        let component = parse_component(input, nodes, index)?;
        pos += sf::write_node(input, nodes, index, &mut out[pos..])?;
        append(out, &mut pos, b": ")?;
        pos += value::write_component(input, component, context, scratch, &mut out[pos..])?;
        append(out, &mut pos, b"\n")?;
        index = nodes[index].next;
    }
}

fn span(input: &[u8], span: Span) -> &[u8] {
    &input[span.start..span.end]
}

const fn equal(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut pos = 0;
    while pos < left.len() {
        if left[pos] != right[pos] {
            return false;
        }
        pos += 1;
    }
    true
}

fn append(out: &mut [u8], pos: &mut usize, bytes: &[u8]) -> Result<(), Error> {
    if bytes.len() > out.len() - *pos {
        return Err(Error::Capacity);
    }
    let end = *pos + bytes.len();
    out[*pos..end].copy_from_slice(bytes);
    *pos = end;
    Ok(())
}
