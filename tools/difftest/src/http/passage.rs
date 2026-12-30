//! The passages of RFC 9112 and RFC 9110 that the judge decides by. A test
//! looks each one up in the text of its RFC.

use std::fmt;

/// How binding a passage is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    /// The sides may differ here.
    May,
    /// A side that does otherwise needs a good reason.
    Should,
    /// A side that does otherwise is wrong.
    Must,
}

/// Words of an RFC.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Passage {
    /// How binding they are.
    pub level: Level,
    /// The RFC's number.
    pub rfc: u16,
    /// The section they are in.
    pub section: &'static str,
    /// The words, with a single space in place of each line break.
    pub words: &'static str,
}

impl fmt::Display for Passage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "RFC {} {}: \"{}\"", self.rfc, self.section, self.words)
    }
}

impl fmt::Debug for Passage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}

macro_rules! passages {
    ($($(#[$doc:meta])* $name:ident = $level:ident $rfc:literal $section:literal $words:literal;)*) => {
        $($(#[$doc])* pub const $name: Passage = Passage {
            level: Level::$level,
            rfc: $rfc,
            section: $section,
            words: $words,
        };)*

        /// Every passage.
        #[cfg(test)]
        const ALL: &[Passage] = &[$($name),*];
    };
}

passages! {
    /// A request that breaks the grammar.
    GRAMMAR = Should 9112 "2.2" "receives a sequence of octets that does not match the HTTP-message grammar aside from the robustness exceptions listed above, the server SHOULD respond with a 400 (Bad Request) response and close the connection";
    /// A request that keeps to the grammar is read as the grammar says.
    READING = Must 9112 "2.2" "The normal procedure for parsing an HTTP message is to read the start-line into a structure, read each header field line into a hash table by field name until the empty line, and then use the parsed data to determine if a message body is expected";
    /// LF alone at the end of a line.
    BARE_LF = May 9112 "2.2" "a recipient MAY recognize a single LF as a line terminator and ignore any preceding CR";
    /// CR inside an element.
    BARE_CR = Must 9112 "2.2" "A recipient of such a bare CR MUST consider that element to be invalid or replace each bare CR with SP before processing the element";
    /// Empty lines before a request.
    EMPTY_LINE = Should 9112 "2.2" "a server that is expecting to receive and parse a request-line SHOULD ignore at least one empty line (CRLF) received prior to the request-line";
    /// Whitespace after the request line.
    LEADING_SPACE = Must 9112 "2.2" "A recipient that receives whitespace between the start-line and the first header field MUST either reject the message as invalid or consume each whitespace-preceded line without further processing of it";
    /// Whitespace between the parts of a request line.
    LINE_SPACE = May 9112 "3" "recipients MAY instead parse on whitespace-delimited word boundaries and, aside from the CRLF terminator, treat any form of whitespace as the SP separator while ignoring preceding or trailing whitespace";
    /// A request line that breaks the grammar.
    REQUEST_LINE = Should 9112 "3.2" "Recipients of an invalid request-line SHOULD respond with either a 400 (Bad Request) error or a 301 (Moved Permanently) redirect with the request-target properly encoded";
    /// No Host, several, or one that is no host.
    HOST = Must 9112 "3.2" "A server MUST respond with a 400 (Bad Request) status code to any HTTP/1.1 request message that lacks a Host header field and to any request message that contains more than one Host header field line or a Host header field with an invalid field value";
    /// The authority of a target in absolute form.
    ABSOLUTE_HOST = Must 9112 "3.2.2" "the origin server MUST ignore the received Host header field (if any) and instead use the host information of the request-target";
    /// A request that names no authority.
    NO_AUTHORITY = May 9112 "3.3" "the server can reject the request or determine whether a configured default applies that is consistent with the incoming connection's context";
    /// Whitespace before a colon.
    COLON_SPACE = Must 9112 "5.1" "A server MUST reject, with a response status code of 400 (Bad Request), any received request message that contains whitespace between a header field name and colon";
    /// Whitespace around a field value.
    VALUE_SPACE = Must 9112 "5.1" "OWS occurring before the first non-whitespace octet of the field line value, or after the last non-whitespace octet of the field line value, is excluded by parsers when extracting the field line value from a field line";
    /// Whitespace around a chunk extension.
    BAD_SPACE = Must 9110 "5.6.3" "A recipient MUST parse for such bad whitespace and remove it before interpreting the protocol element";
    /// Empty members of a list.
    EMPTY_MEMBERS = Must 9110 "5.6.1.2" "A recipient MUST parse and ignore a reasonable number of empty list elements";
    /// A folded field value.
    OBS_FOLD = Must 9112 "5.2" "MUST either reject the message by sending a 400 (Bad Request), preferably with a representation explaining that obsolete line folding is unacceptable, or replace each received obs-fold with one or more SP octets prior to interpreting the field value";
    /// A transfer coding other than chunked.
    CODING = Should 9112 "6.1" "A server that receives a request message with a transfer coding it does not understand SHOULD respond with 501 (Not Implemented)";
    /// A coded response to a client of HTTP/1.0.
    CODED_RESPONSE = Must 9112 "6.1" "A server MUST NOT send a response containing Transfer-Encoding unless the corresponding request indicates HTTP/1.1 (or later minor revisions)";
    /// A coded response without content.
    CODED_EMPTY = Must 9112 "6.1" "A server MUST NOT send a Transfer-Encoding header field in any response with a status code of 1xx (Informational) or 204 (No Content)";
    /// Both length and transfer coding.
    BOTH_FRAMINGS = May 9112 "6.1" "A server MAY reject a request that contains both Content-Length and Transfer-Encoding or process such a request in accordance with the Transfer-Encoding alone";
    /// The connection after both.
    BOTH_CLOSE = Must 9112 "6.1" "Regardless, the server MUST close the connection after responding to such a request to avoid the potential attacks";
    /// A transfer coding in HTTP/1.0.
    OLD_CODING = Must 9112 "6.1" "MUST treat the message as if the framing is faulty, even if a Content-Length is present, and close the connection after processing the message";
    /// Chunked is the last coding, whatever is under it.
    LAST_CHUNKED = May 9112 "6.3" "If a Transfer-Encoding header field is present and the chunked transfer coding (Section 7.1) is the final encoding, the message body length is determined by reading and decoding the chunked data until the transfer coding indicates the data is complete";
    /// Chunked is not the last coding.
    NOT_LAST = Must 9112 "6.3" "the message body length cannot be determined reliably; the server MUST respond with the 400 (Bad Request) status code and then close the connection";
    /// A length that is no number.
    BAD_LENGTH = Must 9112 "6.3" "If the unrecoverable error is in a request message, the server MUST respond with a 400 (Bad Request) status code and then close the connection";
    /// Fewer octets than the length says.
    SHORT_BODY = Must 9112 "6.3" "the recipient MUST consider the message to be incomplete and close the connection";
    /// A body without a length.
    NO_LENGTH = May 9112 "6.3" "A server MAY reject a request that contains a message body but not a Content-Length by responding with 411 (Length Required)";
    /// Content in a response to HEAD.
    HEAD = Must 9110 "9.3.2" "The HEAD method is identical to GET except that the server MUST NOT send content in the response";
    /// Octets after the last response.
    EXTRA = Must 9112 "6.3" "A client MUST NOT process, cache, or forward such extra data as a separate response";
    /// Parameters of the chunked coding.
    CHUNKED_PARAMETERS = Should 9112 "7.1" "The chunked coding does not define any parameters. Their presence SHOULD be treated as an error";
    /// The trailer section.
    TRAILERS = May 9112 "7.1.2" "A recipient that removes the chunked coding from a message MAY selectively retain or discard the received trailer fields";
    /// The end of the stream inside a request.
    INCOMPLETE = May 9112 "8" "A server that receives an incomplete request message, usually due to a canceled request or a triggered timeout exception, MAY send an error response prior to closing the connection";
    /// HTTP/1.0 may go on when it asks.
    KEEP_ALIVE = May 9112 "9.3" "the recipient wishes to honor the HTTP/1.0 \"keep-alive\" mechanism, the connection will persist after the current response";
    /// HTTP/1.0 ends after a response.
    OLD_CLOSE = Must 9112 "9.3" "The connection will close after the current response";
    /// The order of responses.
    ORDER = Must 9112 "9.3.2" "it MUST send the corresponding responses in the same order that the requests were received";
    /// A side closes when it likes.
    MAY_CLOSE = May 9112 "9.5" "A client, server, or proxy MAY close the transport connection at any time";
    /// A side says that it will close.
    SAY_CLOSE = Should 9112 "9.6" "A sender SHOULD send a Connection header field (Section 7.6.1 of [HTTP]) containing the \"close\" connection option when it intends to close a connection";
    /// The client asked for the close.
    CLOSE = Must 9112 "9.6" "A server that receives a \"close\" connection option MUST initiate closure of the connection (see below) after it sends the final response to the request that contained the \"close\" connection option";
    /// The server announced the close.
    SAID_CLOSE = Must 9112 "9.6" "A server that sends a \"close\" connection option MUST initiate closure of the connection (see below) after it sends the response containing the \"close\" connection option";
    /// A URI without a host.
    EMPTY_HOST = Must 9110 "4.2.1" "A recipient that processes such a URI reference MUST reject it as invalid";
    /// A URI with a user's name.
    USERINFO = Should 9110 "4.2.4" "a recipient SHOULD parse for userinfo and treat its presence as an error";
    /// CR or NUL in a field value.
    FIELD_NUL = Must 9110 "5.5" "a recipient of CR, LF, or NUL within a field value MUST either reject the message or replace each of those characters with SP before further processing";
    /// Another control character in a field value.
    FIELD_CONTROL = May 9110 "5.5" "Field values containing other CTL characters are also invalid; however, recipients MAY retain such characters for the sake of robustness";
    /// A later minor version.
    LATER_MINOR = Should 9110 "6.2" "SHOULD process the message as if it were in the highest minor version within that major version to which the recipient is conformant";
    /// The same length twice.
    SAME_LENGTH = May 9110 "8.6" "MAY either reject the message as invalid or replace that invalid field value with a single instance of the decimal value";
    /// A length where there is no content.
    EMPTY_LENGTH = Must 9110 "8.6" "A server MUST NOT send a Content-Length header field in any response with a status code of 1xx (Informational) or 204 (No Content)";
    /// A method that the server does not know.
    METHOD = Should 9110 "9.1" "An origin server that receives a request method that is unrecognized or not implemented SHOULD respond with the 501 (Not Implemented) status code";
    /// An expectation that the server does not know.
    EXPECTATION = May 9110 "10.1.1" "A server that receives an Expect field value containing a member other than 100-continue MAY respond with a 417 (Expectation Failed) status code";
    /// The answer to a client that waits.
    CONTINUE = Must 9110 "10.1.1" "The origin server MUST NOT wait for the content before sending the 100 (Continue) response";
    /// No 100 for a client that did not wait.
    OMIT_CONTINUE = May 9110 "10.1.1" "A server MAY omit sending a 100 (Continue) response if it has already received some or all of the content for the corresponding request";
    /// An interim response to HTTP/1.0.
    OLD_INTERIM = Must 9110 "15.2" "Since HTTP/1.0 did not define any 1xx status codes, a server MUST NOT send a 1xx response to an HTTP/1.0 client";
    /// A major version that the server does not speak.
    MAJOR = May 9110 "6.2" "A server can send a 505 (HTTP Version Not Supported) response if it wishes, for any reason, to refuse service of the client's major protocol version";
}

#[test]
fn every_passage_is_in_its_rfc() {
    let texts = [
        (9110, include_str!("../../../../rfc/texts/rfc9110.txt")),
        (9112, include_str!("../../../../rfc/texts/rfc9112.txt")),
    ];
    let one_line = |text: &str| {
        let words = text.split_whitespace().collect::<Vec<_>>().join(" ");
        // The text breaks a word only after its hyphen.
        words.replace("- ", "-")
    };
    for passage in ALL {
        let (_, text) = texts.iter().find(|(rfc, _)| *rfc == passage.rfc).unwrap();
        let start = format!("\n{}.  ", passage.section);
        let section = text.split(&start).nth(1).expect(passage.section);
        let end = section
            .match_indices("\n\n")
            .map(|(at, _)| &section[at + 2..])
            .find(|rest| {
                rest.starts_with(|c: char| c.is_ascii_digit()) || rest.starts_with("Appendix")
            })
            .map_or(section.len(), |rest| section.len() - rest.len());
        assert!(
            one_line(&section[..end]).contains(&one_line(passage.words)),
            "{passage}"
        );
    }
}
