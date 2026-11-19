use super::{
    Context, Error, Field, Message, SignatureInput, Signatures, lookup, parse_signature,
    parse_signature_input, span, value,
};
use crate::sf::{NONE, Node};

/// Caller-owned storage for one signature field in one HTTP section.
pub struct SignatureFieldStorage<'a> {
    /// Buffer for the combined occurrences of the field.
    pub bytes: &'a mut [u8],
    /// Arena for the parsed field.
    pub nodes: &'a mut [Node],
}

/// Storage for the two signature fields in one header or trailer section.
pub struct SignatureSectionStorage<'a> {
    /// Signature-Input storage.
    pub inputs: SignatureFieldStorage<'a>,
    /// Signature storage.
    pub signatures: SignatureFieldStorage<'a>,
}

/// Signature-Input and Signature dictionaries with unique, paired labels.
pub struct MessageSignatures<'a> {
    inputs: Sections<'a>,
    signatures: Sections<'a>,
}

struct Sections<'a> {
    header: Dictionary<'a>,
    trailer: Dictionary<'a>,
}

struct Dictionary<'a> {
    bytes: &'a [u8],
    nodes: &'a [Node],
}

#[derive(Clone, Copy)]
enum FieldName {
    Input,
    Signature,
}

impl<'a> MessageSignatures<'a> {
    /// Combine and parse signature fields in the target message's headers and trailers.
    ///
    /// Each section combines its own occurrences in received order. Matching labels
    /// can be in different sections. Trailer spans must describe the complete message.
    ///
    /// # Errors
    /// Returns [`Error::Invalid`] for malformed fields, bad spans, or repeated
    /// labels within a section, [`Error::Duplicate`] for a label repeated across
    /// sections or repeated covered components, and [`Error::Missing`] for absent
    /// or unmatched signatures. Returns [`Error::Capacity`] if storage fills.
    /// Errors can leave scratch storage partially populated.
    pub fn parse(
        context: Context<'_>,
        headers: SignatureSectionStorage<'a>,
        trailers: SignatureSectionStorage<'a>,
    ) -> Result<Self, Error> {
        let message = context.message;
        let ranges = match message {
            Message::Request(request) => request.fields,
            Message::Response(response) => response.fields,
        };
        let header = value::selected_fields(context.fields, ranges.headers)?;
        let trailer = value::selected_fields(context.fields, ranges.trailers)?;
        let header_input = parse_field(FieldName::Input, header, context.bytes, headers.inputs)?;
        let header_signature = parse_field(
            FieldName::Signature,
            header,
            context.bytes,
            headers.signatures,
        )?;
        let trailer_input = parse_field(FieldName::Input, trailer, context.bytes, trailers.inputs)?;
        let trailer_signature = parse_field(
            FieldName::Signature,
            trailer,
            context.bytes,
            trailers.signatures,
        )?;
        let inputs = Sections {
            header: header_input,
            trailer: trailer_input,
        };
        let signatures = Sections {
            header: header_signature,
            trailer: trailer_signature,
        };
        validate_pairs(&inputs, &signatures)?;
        Ok(Self { inputs, signatures })
    }

    /// Select the covered components and metadata for a paired label.
    ///
    /// # Errors
    /// Returns [`Error::Missing`] if the label is absent.
    pub fn input(&self, label: &[u8]) -> Result<SignatureInput<'a>, Error> {
        match self.inputs.header.lookup(label) {
            Ok(index) => Ok(self.inputs.header.input(index)),
            Err(_) => Ok(self
                .inputs
                .trailer
                .input(self.inputs.trailer.lookup(label)?)),
        }
    }

    /// Copy the signature octets for a paired label.
    ///
    /// # Errors
    /// Returns [`Error::Missing`] if the label is absent or [`Error::Capacity`]
    /// if the decoded signature does not fit. A capacity error can leave a prefix in `out`.
    pub fn signature(&self, label: &[u8], out: &mut [u8]) -> Result<usize, Error> {
        match self.signatures.header.copy_signature(label, out) {
            Err(Error::Missing) => self.signatures.trailer.copy_signature(label, out),
            result => result,
        }
    }
}

fn validate_pairs(inputs: &Sections<'_>, signatures: &Sections<'_>) -> Result<(), Error> {
    inputs.reject_repeated_labels()?;
    signatures.reject_repeated_labels()?;
    inputs.require_labels_in(signatures)?;
    signatures.require_labels_in(inputs)?;
    if inputs.header.nodes.is_empty() && inputs.trailer.nodes.is_empty() {
        return Err(Error::Missing);
    }
    Ok(())
}

fn parse_field<'a>(
    field: FieldName,
    fields: &[Field],
    bytes: &[u8],
    store: SignatureFieldStorage<'a>,
) -> Result<Dictionary<'a>, Error> {
    let name: &[u8] = match field {
        FieldName::Input => b"signature-input",
        FieldName::Signature => b"signature",
    };
    let SignatureFieldStorage {
        bytes: combined,
        nodes,
    } = store;
    let len = match value::combine_signature_lines(name, fields, bytes, combined) {
        Ok(len) => len,
        Err(Error::Missing) => {
            return Ok(Dictionary {
                bytes: &[],
                nodes: &[],
            });
        }
        Err(error) => return Err(error),
    };
    let input = &combined[..len];
    match field {
        FieldName::Input => {
            let parsed = parse_signature_input(input, nodes)?;
            Ok(Dictionary {
                bytes: parsed.input,
                nodes: parsed.nodes,
            })
        }
        FieldName::Signature => {
            let parsed = parse_signature(input, nodes)?;
            Ok(Dictionary {
                bytes: parsed.input,
                nodes: parsed.nodes,
            })
        }
    }
}

impl Sections<'_> {
    fn reject_repeated_labels(&self) -> Result<(), Error> {
        reject_repeated_labels(
            self.header.bytes,
            self.header.nodes,
            self.trailer.bytes,
            self.trailer.nodes,
        )
    }

    fn require_labels_in(&self, other: &Self) -> Result<(), Error> {
        self.header.require_labels_in(other)?;
        self.trailer.require_labels_in(other)
    }
}

impl<'a> Dictionary<'a> {
    fn lookup(&self, label: &[u8]) -> Result<usize, Error> {
        lookup_label(self.bytes, self.nodes, label)
    }

    fn require_labels_in(&self, other: &Sections<'_>) -> Result<(), Error> {
        require_labels_in(
            self.bytes,
            self.nodes,
            other.header.bytes,
            other.header.nodes,
            other.trailer.bytes,
            other.trailer.nodes,
        )
    }

    const fn input(&self, index: usize) -> SignatureInput<'a> {
        SignatureInput {
            input: self.bytes,
            nodes: self.nodes,
            index,
        }
    }

    fn copy_signature(&self, label: &[u8], out: &mut [u8]) -> Result<usize, Error> {
        if self.nodes.is_empty() {
            return Err(Error::Missing);
        }
        let signatures = Signatures {
            input: self.bytes,
            nodes: self.nodes,
        };
        signatures.get(label, out)
    }
}

const fn first_label(nodes: &[Node]) -> usize {
    if nodes.is_empty() {
        NONE
    } else {
        nodes[0].children
    }
}

fn lookup_label(bytes: &[u8], nodes: &[Node], label: &[u8]) -> Result<usize, Error> {
    if nodes.is_empty() {
        return Err(Error::Missing);
    }
    lookup(bytes, nodes, label)
}

fn reject_repeated_labels(
    header_bytes: &[u8],
    header_nodes: &[Node],
    trailer_bytes: &[u8],
    trailer_nodes: &[Node],
) -> Result<(), Error> {
    let mut member = first_label(header_nodes);
    while member != NONE {
        let label = span(header_bytes, header_nodes[member].key);
        if lookup_label(trailer_bytes, trailer_nodes, label).is_ok() {
            return Err(Error::Duplicate);
        }
        member = header_nodes[member].next;
    }
    Ok(())
}

fn require_labels_in(
    bytes: &[u8],
    nodes: &[Node],
    header_bytes: &[u8],
    header_nodes: &[Node],
    trailer_bytes: &[u8],
    trailer_nodes: &[Node],
) -> Result<(), Error> {
    let mut member = first_label(nodes);
    while member != NONE {
        let label = span(bytes, nodes[member].key);
        require_label_in(
            label,
            header_bytes,
            header_nodes,
            trailer_bytes,
            trailer_nodes,
        )?;
        member = nodes[member].next;
    }
    Ok(())
}

fn require_label_in(
    label: &[u8],
    header_bytes: &[u8],
    header_nodes: &[Node],
    trailer_bytes: &[u8],
    trailer_nodes: &[Node],
) -> Result<(), Error> {
    if lookup_label(header_bytes, header_nodes, label).is_ok() {
        return Ok(());
    }
    lookup_label(trailer_bytes, trailer_nodes, label)?;
    Ok(())
}
