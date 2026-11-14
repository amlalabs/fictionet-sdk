//! IPP, the Internet Printing Protocol: reading and writing requests and
//! responses, with no I/O.
//!
//! `Message` implements `Wire` for complete IPP values, and `Head` decodes
//! attribute sections while leaving document bytes unread. There is no
//! print-job session or printer server layer, HTTP transport, or document
//! renderer.
//!
//! IPP is how computers talk to printers. A client sends a request in the
//! body of an HTTP POST, usually to TCP port 631, with the media type
//! `application/ipp`. The printer answers in the body of the HTTP
//! response. Both messages share one binary layout: a version, an
//! operation ID (in a request) or a status code (in a response), a request
//! ID, groups of attributes, an end tag, and then any document data, such
//! as the pages of a print job. This module follows RFC 8010 (the
//! encoding) and RFC 8011 (the model, with its operation and status
//! codes).
//!
//! Nothing here reads a socket or parses HTTP. A world that plays a
//! printer takes the body of each POST, reads its attributes with
//! [`Stream<Head>`](fictionet::stdlib::codec::Stream) (or parses the whole [`Message`]),
//! and writes the bytes of its reply as the HTTP response body. Which
//! operations the printer supports, which attributes it has, and what it
//! does with a document are up to world code.
//!
//! Each length field is checked before it is used, the attribute
//! section may be at most [`MAX_HEAD`] bytes, and collections may nest at
//! most [`MAX_DEPTH`] deep. A group that names one attribute twice is
//! refused, as RFC 8011 recommends. Names, and values with a fixed size,
//! must have the form [`Attribute::name`] and [`Value`] describe. Writers
//! refuse values that cannot be written unchanged. After the head item,
//! the document remains unread for `Stream::swap` into a bounded collector.
//!
//! ```
//! use fictionet::stdlib::codec::{Stream, Wire};
//! use fictionet::stdlib::protocols::ipp::{operation, status, tag, Attribute, Head, Header, Message, Value};
//!
//! // An HTTP request body asking for the printer's attributes.
//! let request = Message::request(operation::GET_PRINTER_ATTRIBUTES, 7);
//! let body = Wire::to_bytes(&Header::from(request)).unwrap();
//! let mut stream = Stream::new(Head::new());
//! assert_eq!(stream.push(&body), body.len());
//! let request = stream.next().unwrap().unwrap().unwrap();
//! assert_eq!(request.code, operation::GET_PRINTER_ATTRIBUTES);
//! assert_eq!(stream.next(), None);
//!
//! // The reply echoes the version and request ID.
//! let mut reply = Message::request(status::SUCCESSFUL_OK, request.request_id);
//! reply.version = request.version;
//! reply.add(tag::PRINTER_ATTRIBUTES, Attribute::new("printer-name", Value::Name("lobby".into())));
//! reply.add(tag::PRINTER_ATTRIBUTES, Attribute::new("printer-state", Value::Enum(3)));
//! let reply = Header::from(reply);
//! let bytes = Wire::to_bytes(&reply).unwrap();
//! assert_eq!(&bytes[..8], [1, 1, 0, 0, 0, 0, 0, 7]);
//! assert_eq!(<Header as Wire>::parse(&bytes).unwrap(), reply);
//! ```

use std::collections::BTreeSet;

use fictionet::stdlib::codec::{Decode, Step, Wire};

/// The TCP port IPP printers listen on.
pub const PORT: u16 = 631;
/// The HTTP media type of an IPP request or response body.
pub const MEDIA_TYPE: &str = "application/ipp";
/// The length of the fixed start of a message: the version, the operation
/// ID or status code, and the request ID.
pub const HEADER_LEN: usize = 8;
/// The longest name or value one attribute field may hold. Lengths are
/// signed 16-bit numbers on the wire, so a length above this is negative
/// and refused.
pub const MAX_FIELD: usize = 0x7fff;
/// The longest attribute or member name: RFC 8011 section 5.1.4 limits
/// keywords to 255 bytes.
pub const MAX_NAME: usize = 255;
/// The longest attribute section a reader takes: the header, every
/// attribute, and the end tag. The document data after it is not counted.
pub const MAX_HEAD: usize = 1 << 20;
/// How deep collections may nest. A collection inside an attribute is at
/// depth 1, a collection inside that one at depth 2, and so on.
pub const MAX_DEPTH: usize = 16;

/// Tags: the byte before each group (delimiter tags) and before each value
/// (value tags). Delimiter tags are below 0x10.
pub mod tag {
    #![allow(missing_docs)]
    // Delimiter tags.
    pub const OPERATION_ATTRIBUTES: u8 = 0x01;
    pub const JOB_ATTRIBUTES: u8 = 0x02;
    /// Ends the attribute section. Document data follows.
    pub const END_OF_ATTRIBUTES: u8 = 0x03;
    pub const PRINTER_ATTRIBUTES: u8 = 0x04;
    pub const UNSUPPORTED_ATTRIBUTES: u8 = 0x05;
    pub const SUBSCRIPTION_ATTRIBUTES: u8 = 0x06;
    pub const EVENT_NOTIFICATION_ATTRIBUTES: u8 = 0x07;
    pub const RESOURCE_ATTRIBUTES: u8 = 0x08;
    pub const DOCUMENT_ATTRIBUTES: u8 = 0x09;
    pub const SYSTEM_ATTRIBUTES: u8 = 0x0a;
    // Out-of-band value tags, 0x10 to 0x1f.
    pub const UNSUPPORTED: u8 = 0x10;
    pub const UNKNOWN: u8 = 0x12;
    pub const NO_VALUE: u8 = 0x13;
    pub const NOT_SETTABLE: u8 = 0x15;
    pub const DELETE_ATTRIBUTE: u8 = 0x16;
    pub const ADMIN_DEFINE: u8 = 0x17;
    // Integer value tags.
    pub const INTEGER: u8 = 0x21;
    pub const BOOLEAN: u8 = 0x22;
    pub const ENUM: u8 = 0x23;
    // Octet-string value tags.
    pub const OCTET_STRING: u8 = 0x30;
    pub const DATE_TIME: u8 = 0x31;
    pub const RESOLUTION: u8 = 0x32;
    pub const RANGE_OF_INTEGER: u8 = 0x33;
    /// Begins a collection.
    pub const BEG_COLLECTION: u8 = 0x34;
    pub const TEXT_WITH_LANGUAGE: u8 = 0x35;
    pub const NAME_WITH_LANGUAGE: u8 = 0x36;
    /// Ends a collection.
    pub const END_COLLECTION: u8 = 0x37;
    // Character-string value tags.
    pub const TEXT_WITHOUT_LANGUAGE: u8 = 0x41;
    pub const NAME_WITHOUT_LANGUAGE: u8 = 0x42;
    pub const KEYWORD: u8 = 0x44;
    pub const URI: u8 = 0x45;
    pub const URI_SCHEME: u8 = 0x46;
    pub const CHARSET: u8 = 0x47;
    pub const NATURAL_LANGUAGE: u8 = 0x48;
    pub const MIME_MEDIA_TYPE: u8 = 0x49;
    /// A collection member name.
    pub const MEMBER_ATTR_NAME: u8 = 0x4a;
    /// The first four bytes of the value hold the real tag.
    pub const EXTENSION: u8 = 0x7f;
}

/// Operation IDs, from RFC 8011 and the IANA IPP registry.
pub mod operation {
    #![allow(missing_docs)]
    pub const PRINT_JOB: u16 = 0x0002;
    pub const PRINT_URI: u16 = 0x0003;
    pub const VALIDATE_JOB: u16 = 0x0004;
    pub const CREATE_JOB: u16 = 0x0005;
    pub const SEND_DOCUMENT: u16 = 0x0006;
    pub const SEND_URI: u16 = 0x0007;
    pub const CANCEL_JOB: u16 = 0x0008;
    pub const GET_JOB_ATTRIBUTES: u16 = 0x0009;
    pub const GET_JOBS: u16 = 0x000a;
    pub const GET_PRINTER_ATTRIBUTES: u16 = 0x000b;
    pub const HOLD_JOB: u16 = 0x000c;
    pub const RELEASE_JOB: u16 = 0x000d;
    pub const RESTART_JOB: u16 = 0x000e;
    pub const PAUSE_PRINTER: u16 = 0x0010;
    pub const RESUME_PRINTER: u16 = 0x0011;
    pub const PURGE_JOBS: u16 = 0x0012;
    pub const SET_PRINTER_ATTRIBUTES: u16 = 0x0013;
    pub const SET_JOB_ATTRIBUTES: u16 = 0x0014;
    pub const GET_PRINTER_SUPPORTED_VALUES: u16 = 0x0015;
    pub const CREATE_PRINTER_SUBSCRIPTIONS: u16 = 0x0016;
    pub const CREATE_JOB_SUBSCRIPTIONS: u16 = 0x0017;
    pub const GET_SUBSCRIPTION_ATTRIBUTES: u16 = 0x0018;
    pub const GET_SUBSCRIPTIONS: u16 = 0x0019;
    pub const RENEW_SUBSCRIPTION: u16 = 0x001a;
    pub const CANCEL_SUBSCRIPTION: u16 = 0x001b;
    pub const GET_NOTIFICATIONS: u16 = 0x001c;
    pub const GET_RESOURCE_ATTRIBUTES: u16 = 0x001e;
    pub const GET_RESOURCES: u16 = 0x0020;
    pub const ENABLE_PRINTER: u16 = 0x0022;
    pub const DISABLE_PRINTER: u16 = 0x0023;
    pub const PAUSE_PRINTER_AFTER_CURRENT_JOB: u16 = 0x0024;
    pub const HOLD_NEW_JOBS: u16 = 0x0025;
    pub const RELEASE_HELD_NEW_JOBS: u16 = 0x0026;
    pub const DEACTIVATE_PRINTER: u16 = 0x0027;
    pub const ACTIVATE_PRINTER: u16 = 0x0028;
    pub const RESTART_PRINTER: u16 = 0x0029;
    pub const SHUTDOWN_PRINTER: u16 = 0x002a;
    pub const STARTUP_PRINTER: u16 = 0x002b;
    pub const REPROCESS_JOB: u16 = 0x002c;
    pub const CANCEL_CURRENT_JOB: u16 = 0x002d;
    pub const SUSPEND_CURRENT_JOB: u16 = 0x002e;
    pub const RESUME_JOB: u16 = 0x002f;
    pub const PROMOTE_JOB: u16 = 0x0030;
    pub const SCHEDULE_JOB_AFTER: u16 = 0x0031;
    pub const CANCEL_DOCUMENT: u16 = 0x0033;
    pub const GET_DOCUMENT_ATTRIBUTES: u16 = 0x0034;
    pub const GET_DOCUMENTS: u16 = 0x0035;
    pub const DELETE_DOCUMENT: u16 = 0x0036;
    pub const SET_DOCUMENT_ATTRIBUTES: u16 = 0x0037;
    pub const CANCEL_JOBS: u16 = 0x0038;
    pub const CANCEL_MY_JOBS: u16 = 0x0039;
    pub const RESUBMIT_JOB: u16 = 0x003a;
    pub const CLOSE_JOB: u16 = 0x003b;
    pub const IDENTIFY_PRINTER: u16 = 0x003c;
    pub const VALIDATE_DOCUMENT: u16 = 0x003d;
}

/// Status codes, from RFC 8011 and the IANA IPP registry.
pub mod status {
    #![allow(missing_docs)]
    pub const SUCCESSFUL_OK: u16 = 0x0000;
    pub const SUCCESSFUL_OK_IGNORED_OR_SUBSTITUTED_ATTRIBUTES: u16 = 0x0001;
    pub const SUCCESSFUL_OK_CONFLICTING_ATTRIBUTES: u16 = 0x0002;
    pub const SUCCESSFUL_OK_IGNORED_SUBSCRIPTIONS: u16 = 0x0003;
    pub const SUCCESSFUL_OK_TOO_MANY_EVENTS: u16 = 0x0005;
    pub const SUCCESSFUL_OK_EVENTS_COMPLETE: u16 = 0x0007;
    pub const CLIENT_ERROR_BAD_REQUEST: u16 = 0x0400;
    pub const CLIENT_ERROR_FORBIDDEN: u16 = 0x0401;
    pub const CLIENT_ERROR_NOT_AUTHENTICATED: u16 = 0x0402;
    pub const CLIENT_ERROR_NOT_AUTHORIZED: u16 = 0x0403;
    pub const CLIENT_ERROR_NOT_POSSIBLE: u16 = 0x0404;
    pub const CLIENT_ERROR_TIMEOUT: u16 = 0x0405;
    pub const CLIENT_ERROR_NOT_FOUND: u16 = 0x0406;
    pub const CLIENT_ERROR_GONE: u16 = 0x0407;
    pub const CLIENT_ERROR_REQUEST_ENTITY_TOO_LARGE: u16 = 0x0408;
    pub const CLIENT_ERROR_REQUEST_VALUE_TOO_LONG: u16 = 0x0409;
    pub const CLIENT_ERROR_DOCUMENT_FORMAT_NOT_SUPPORTED: u16 = 0x040a;
    pub const CLIENT_ERROR_ATTRIBUTES_OR_VALUES_NOT_SUPPORTED: u16 = 0x040b;
    pub const CLIENT_ERROR_URI_SCHEME_NOT_SUPPORTED: u16 = 0x040c;
    pub const CLIENT_ERROR_CHARSET_NOT_SUPPORTED: u16 = 0x040d;
    pub const CLIENT_ERROR_CONFLICTING_ATTRIBUTES: u16 = 0x040e;
    pub const CLIENT_ERROR_COMPRESSION_NOT_SUPPORTED: u16 = 0x040f;
    pub const CLIENT_ERROR_COMPRESSION_ERROR: u16 = 0x0410;
    pub const CLIENT_ERROR_DOCUMENT_FORMAT_ERROR: u16 = 0x0411;
    pub const CLIENT_ERROR_DOCUMENT_ACCESS_ERROR: u16 = 0x0412;
    pub const CLIENT_ERROR_ATTRIBUTES_NOT_SETTABLE: u16 = 0x0413;
    pub const CLIENT_ERROR_IGNORED_ALL_SUBSCRIPTIONS: u16 = 0x0414;
    pub const CLIENT_ERROR_TOO_MANY_SUBSCRIPTIONS: u16 = 0x0415;
    pub const CLIENT_ERROR_DOCUMENT_PASSWORD_ERROR: u16 = 0x0418;
    pub const CLIENT_ERROR_DOCUMENT_PERMISSION_ERROR: u16 = 0x0419;
    pub const CLIENT_ERROR_DOCUMENT_SECURITY_ERROR: u16 = 0x041a;
    pub const CLIENT_ERROR_DOCUMENT_UNPRINTABLE_ERROR: u16 = 0x041b;
    pub const CLIENT_ERROR_ACCOUNT_INFO_NEEDED: u16 = 0x041c;
    pub const CLIENT_ERROR_ACCOUNT_CLOSED: u16 = 0x041d;
    pub const CLIENT_ERROR_ACCOUNT_LIMIT_REACHED: u16 = 0x041e;
    pub const CLIENT_ERROR_ACCOUNT_AUTHORIZATION_FAILED: u16 = 0x041f;
    pub const CLIENT_ERROR_NOT_FETCHABLE: u16 = 0x0420;
    pub const SERVER_ERROR_INTERNAL_ERROR: u16 = 0x0500;
    pub const SERVER_ERROR_OPERATION_NOT_SUPPORTED: u16 = 0x0501;
    pub const SERVER_ERROR_SERVICE_UNAVAILABLE: u16 = 0x0502;
    pub const SERVER_ERROR_VERSION_NOT_SUPPORTED: u16 = 0x0503;
    pub const SERVER_ERROR_DEVICE_ERROR: u16 = 0x0504;
    pub const SERVER_ERROR_TEMPORARY_ERROR: u16 = 0x0505;
    pub const SERVER_ERROR_NOT_ACCEPTING_JOBS: u16 = 0x0506;
    pub const SERVER_ERROR_BUSY: u16 = 0x0507;
    pub const SERVER_ERROR_JOB_CANCELED: u16 = 0x0508;
    pub const SERVER_ERROR_MULTIPLE_DOCUMENT_JOBS_NOT_SUPPORTED: u16 = 0x0509;
    pub const SERVER_ERROR_PRINTER_IS_DEACTIVATED: u16 = 0x050a;
    pub const SERVER_ERROR_TOO_MANY_JOBS: u16 = 0x050b;
    pub const SERVER_ERROR_TOO_MANY_DOCUMENTS: u16 = 0x050c;

    /// Whether `code` is in the successful class, 0x0000 to 0x00ff.
    pub fn is_successful(code: u16) -> bool {
        code <= 0x00ff
    }
}

const OPERATION_NAMES: &[(u16, &str)] = &[
    (operation::PRINT_JOB, "Print-Job"),
    (operation::PRINT_URI, "Print-URI"),
    (operation::VALIDATE_JOB, "Validate-Job"),
    (operation::CREATE_JOB, "Create-Job"),
    (operation::SEND_DOCUMENT, "Send-Document"),
    (operation::SEND_URI, "Send-URI"),
    (operation::CANCEL_JOB, "Cancel-Job"),
    (operation::GET_JOB_ATTRIBUTES, "Get-Job-Attributes"),
    (operation::GET_JOBS, "Get-Jobs"),
    (operation::GET_PRINTER_ATTRIBUTES, "Get-Printer-Attributes"),
    (operation::HOLD_JOB, "Hold-Job"),
    (operation::RELEASE_JOB, "Release-Job"),
    (operation::RESTART_JOB, "Restart-Job"),
    (operation::PAUSE_PRINTER, "Pause-Printer"),
    (operation::RESUME_PRINTER, "Resume-Printer"),
    (operation::PURGE_JOBS, "Purge-Jobs"),
    (operation::SET_PRINTER_ATTRIBUTES, "Set-Printer-Attributes"),
    (operation::SET_JOB_ATTRIBUTES, "Set-Job-Attributes"),
    (
        operation::GET_PRINTER_SUPPORTED_VALUES,
        "Get-Printer-Supported-Values",
    ),
    (
        operation::CREATE_PRINTER_SUBSCRIPTIONS,
        "Create-Printer-Subscriptions",
    ),
    (
        operation::CREATE_JOB_SUBSCRIPTIONS,
        "Create-Job-Subscriptions",
    ),
    (
        operation::GET_SUBSCRIPTION_ATTRIBUTES,
        "Get-Subscription-Attributes",
    ),
    (operation::GET_SUBSCRIPTIONS, "Get-Subscriptions"),
    (operation::RENEW_SUBSCRIPTION, "Renew-Subscription"),
    (operation::CANCEL_SUBSCRIPTION, "Cancel-Subscription"),
    (operation::GET_NOTIFICATIONS, "Get-Notifications"),
    (
        operation::GET_RESOURCE_ATTRIBUTES,
        "Get-Resource-Attributes",
    ),
    (operation::GET_RESOURCES, "Get-Resources"),
    (operation::ENABLE_PRINTER, "Enable-Printer"),
    (operation::DISABLE_PRINTER, "Disable-Printer"),
    (
        operation::PAUSE_PRINTER_AFTER_CURRENT_JOB,
        "Pause-Printer-After-Current-Job",
    ),
    (operation::HOLD_NEW_JOBS, "Hold-New-Jobs"),
    (operation::RELEASE_HELD_NEW_JOBS, "Release-Held-New-Jobs"),
    (operation::DEACTIVATE_PRINTER, "Deactivate-Printer"),
    (operation::ACTIVATE_PRINTER, "Activate-Printer"),
    (operation::RESTART_PRINTER, "Restart-Printer"),
    (operation::SHUTDOWN_PRINTER, "Shutdown-Printer"),
    (operation::STARTUP_PRINTER, "Startup-Printer"),
    (operation::REPROCESS_JOB, "Reprocess-Job"),
    (operation::CANCEL_CURRENT_JOB, "Cancel-Current-Job"),
    (operation::SUSPEND_CURRENT_JOB, "Suspend-Current-Job"),
    (operation::RESUME_JOB, "Resume-Job"),
    (operation::PROMOTE_JOB, "Promote-Job"),
    (operation::SCHEDULE_JOB_AFTER, "Schedule-Job-After"),
    (operation::CANCEL_DOCUMENT, "Cancel-Document"),
    (
        operation::GET_DOCUMENT_ATTRIBUTES,
        "Get-Document-Attributes",
    ),
    (operation::GET_DOCUMENTS, "Get-Documents"),
    (operation::DELETE_DOCUMENT, "Delete-Document"),
    (
        operation::SET_DOCUMENT_ATTRIBUTES,
        "Set-Document-Attributes",
    ),
    (operation::CANCEL_JOBS, "Cancel-Jobs"),
    (operation::CANCEL_MY_JOBS, "Cancel-My-Jobs"),
    (operation::RESUBMIT_JOB, "Resubmit-Job"),
    (operation::CLOSE_JOB, "Close-Job"),
    (operation::IDENTIFY_PRINTER, "Identify-Printer"),
    (operation::VALIDATE_DOCUMENT, "Validate-Document"),
];

const STATUS_NAMES: &[(u16, &str)] = &[
    (status::SUCCESSFUL_OK, "successful-ok"),
    (
        status::SUCCESSFUL_OK_IGNORED_OR_SUBSTITUTED_ATTRIBUTES,
        "successful-ok-ignored-or-substituted-attributes",
    ),
    (
        status::SUCCESSFUL_OK_CONFLICTING_ATTRIBUTES,
        "successful-ok-conflicting-attributes",
    ),
    (
        status::SUCCESSFUL_OK_IGNORED_SUBSCRIPTIONS,
        "successful-ok-ignored-subscriptions",
    ),
    (
        status::SUCCESSFUL_OK_TOO_MANY_EVENTS,
        "successful-ok-too-many-events",
    ),
    (
        status::SUCCESSFUL_OK_EVENTS_COMPLETE,
        "successful-ok-events-complete",
    ),
    (status::CLIENT_ERROR_BAD_REQUEST, "client-error-bad-request"),
    (status::CLIENT_ERROR_FORBIDDEN, "client-error-forbidden"),
    (
        status::CLIENT_ERROR_NOT_AUTHENTICATED,
        "client-error-not-authenticated",
    ),
    (
        status::CLIENT_ERROR_NOT_AUTHORIZED,
        "client-error-not-authorized",
    ),
    (
        status::CLIENT_ERROR_NOT_POSSIBLE,
        "client-error-not-possible",
    ),
    (status::CLIENT_ERROR_TIMEOUT, "client-error-timeout"),
    (status::CLIENT_ERROR_NOT_FOUND, "client-error-not-found"),
    (status::CLIENT_ERROR_GONE, "client-error-gone"),
    (
        status::CLIENT_ERROR_REQUEST_ENTITY_TOO_LARGE,
        "client-error-request-entity-too-large",
    ),
    (
        status::CLIENT_ERROR_REQUEST_VALUE_TOO_LONG,
        "client-error-request-value-too-long",
    ),
    (
        status::CLIENT_ERROR_DOCUMENT_FORMAT_NOT_SUPPORTED,
        "client-error-document-format-not-supported",
    ),
    (
        status::CLIENT_ERROR_ATTRIBUTES_OR_VALUES_NOT_SUPPORTED,
        "client-error-attributes-or-values-not-supported",
    ),
    (
        status::CLIENT_ERROR_URI_SCHEME_NOT_SUPPORTED,
        "client-error-uri-scheme-not-supported",
    ),
    (
        status::CLIENT_ERROR_CHARSET_NOT_SUPPORTED,
        "client-error-charset-not-supported",
    ),
    (
        status::CLIENT_ERROR_CONFLICTING_ATTRIBUTES,
        "client-error-conflicting-attributes",
    ),
    (
        status::CLIENT_ERROR_COMPRESSION_NOT_SUPPORTED,
        "client-error-compression-not-supported",
    ),
    (
        status::CLIENT_ERROR_COMPRESSION_ERROR,
        "client-error-compression-error",
    ),
    (
        status::CLIENT_ERROR_DOCUMENT_FORMAT_ERROR,
        "client-error-document-format-error",
    ),
    (
        status::CLIENT_ERROR_DOCUMENT_ACCESS_ERROR,
        "client-error-document-access-error",
    ),
    (
        status::CLIENT_ERROR_ATTRIBUTES_NOT_SETTABLE,
        "client-error-attributes-not-settable",
    ),
    (
        status::CLIENT_ERROR_IGNORED_ALL_SUBSCRIPTIONS,
        "client-error-ignored-all-subscriptions",
    ),
    (
        status::CLIENT_ERROR_TOO_MANY_SUBSCRIPTIONS,
        "client-error-too-many-subscriptions",
    ),
    (
        status::CLIENT_ERROR_DOCUMENT_PASSWORD_ERROR,
        "client-error-document-password-error",
    ),
    (
        status::CLIENT_ERROR_DOCUMENT_PERMISSION_ERROR,
        "client-error-document-permission-error",
    ),
    (
        status::CLIENT_ERROR_DOCUMENT_SECURITY_ERROR,
        "client-error-document-security-error",
    ),
    (
        status::CLIENT_ERROR_DOCUMENT_UNPRINTABLE_ERROR,
        "client-error-document-unprintable-error",
    ),
    (
        status::CLIENT_ERROR_ACCOUNT_INFO_NEEDED,
        "client-error-account-info-needed",
    ),
    (
        status::CLIENT_ERROR_ACCOUNT_CLOSED,
        "client-error-account-closed",
    ),
    (
        status::CLIENT_ERROR_ACCOUNT_LIMIT_REACHED,
        "client-error-account-limit-reached",
    ),
    (
        status::CLIENT_ERROR_ACCOUNT_AUTHORIZATION_FAILED,
        "client-error-account-authorization-failed",
    ),
    (
        status::CLIENT_ERROR_NOT_FETCHABLE,
        "client-error-not-fetchable",
    ),
    (
        status::SERVER_ERROR_INTERNAL_ERROR,
        "server-error-internal-error",
    ),
    (
        status::SERVER_ERROR_OPERATION_NOT_SUPPORTED,
        "server-error-operation-not-supported",
    ),
    (
        status::SERVER_ERROR_SERVICE_UNAVAILABLE,
        "server-error-service-unavailable",
    ),
    (
        status::SERVER_ERROR_VERSION_NOT_SUPPORTED,
        "server-error-version-not-supported",
    ),
    (
        status::SERVER_ERROR_DEVICE_ERROR,
        "server-error-device-error",
    ),
    (
        status::SERVER_ERROR_TEMPORARY_ERROR,
        "server-error-temporary-error",
    ),
    (
        status::SERVER_ERROR_NOT_ACCEPTING_JOBS,
        "server-error-not-accepting-jobs",
    ),
    (status::SERVER_ERROR_BUSY, "server-error-busy"),
    (
        status::SERVER_ERROR_JOB_CANCELED,
        "server-error-job-canceled",
    ),
    (
        status::SERVER_ERROR_MULTIPLE_DOCUMENT_JOBS_NOT_SUPPORTED,
        "server-error-multiple-document-jobs-not-supported",
    ),
    (
        status::SERVER_ERROR_PRINTER_IS_DEACTIVATED,
        "server-error-printer-is-deactivated",
    ),
    (
        status::SERVER_ERROR_TOO_MANY_JOBS,
        "server-error-too-many-jobs",
    ),
    (
        status::SERVER_ERROR_TOO_MANY_DOCUMENTS,
        "server-error-too-many-documents",
    ),
];

/// The registered name of an operation ID, such as `"Print-Job"` for 2.
pub fn operation_name(id: u16) -> Option<&'static str> {
    OPERATION_NAMES
        .iter()
        .find(|(c, _)| *c == id)
        .map(|(_, n)| *n)
}

/// The operation ID with a registered name, such as 2 for `"Print-Job"`.
/// Case matters, as in the registry.
pub fn operation_by_name(name: &str) -> Option<u16> {
    OPERATION_NAMES
        .iter()
        .find(|(_, n)| *n == name)
        .map(|(c, _)| *c)
}

/// The registered name of a status code, such as `"successful-ok"` for 0.
pub fn status_name(code: u16) -> Option<&'static str> {
    STATUS_NAMES
        .iter()
        .find(|(c, _)| *c == code)
        .map(|(_, n)| *n)
}

/// The status code with a registered name, such as 0x0406 for
/// `"client-error-not-found"`.
pub fn status_by_name(name: &str) -> Option<u16> {
    STATUS_NAMES
        .iter()
        .find(|(_, n)| *n == name)
        .map(|(c, _)| *c)
}

/// The name of a delimiter or value tag, such as `"keyword"` for 0x44.
pub fn tag_name(t: u8) -> Option<&'static str> {
    Some(match t {
        tag::OPERATION_ATTRIBUTES => "operation-attributes-tag",
        tag::JOB_ATTRIBUTES => "job-attributes-tag",
        tag::END_OF_ATTRIBUTES => "end-of-attributes-tag",
        tag::PRINTER_ATTRIBUTES => "printer-attributes-tag",
        tag::UNSUPPORTED_ATTRIBUTES => "unsupported-attributes-tag",
        tag::SUBSCRIPTION_ATTRIBUTES => "subscription-attributes-tag",
        tag::EVENT_NOTIFICATION_ATTRIBUTES => "event-notification-attributes-tag",
        tag::RESOURCE_ATTRIBUTES => "resource-attributes-tag",
        tag::DOCUMENT_ATTRIBUTES => "document-attributes-tag",
        tag::SYSTEM_ATTRIBUTES => "system-attributes-tag",
        tag::UNSUPPORTED => "unsupported",
        tag::UNKNOWN => "unknown",
        tag::NO_VALUE => "no-value",
        tag::NOT_SETTABLE => "not-settable",
        tag::DELETE_ATTRIBUTE => "delete-attribute",
        tag::ADMIN_DEFINE => "admin-define",
        tag::INTEGER => "integer",
        tag::BOOLEAN => "boolean",
        tag::ENUM => "enum",
        tag::OCTET_STRING => "octetString",
        tag::DATE_TIME => "dateTime",
        tag::RESOLUTION => "resolution",
        tag::RANGE_OF_INTEGER => "rangeOfInteger",
        tag::BEG_COLLECTION => "begCollection",
        tag::TEXT_WITH_LANGUAGE => "textWithLanguage",
        tag::NAME_WITH_LANGUAGE => "nameWithLanguage",
        tag::END_COLLECTION => "endCollection",
        tag::TEXT_WITHOUT_LANGUAGE => "textWithoutLanguage",
        tag::NAME_WITHOUT_LANGUAGE => "nameWithoutLanguage",
        tag::KEYWORD => "keyword",
        tag::URI => "uri",
        tag::URI_SCHEME => "uriScheme",
        tag::CHARSET => "charset",
        tag::NATURAL_LANGUAGE => "naturalLanguage",
        tag::MIME_MEDIA_TYPE => "mimeMediaType",
        tag::MEMBER_ATTR_NAME => "memberAttrName",
        tag::EXTENSION => "extension",
        _ => return None,
    })
}

/// Whether `t` is a value tag this module does not give a meaning to, so
/// its value is kept as [`Value::Unknown`].
fn is_unknown_tag(t: u8) -> bool {
    matches!(t, 0x20 | 0x24..=0x2f | 0x38..=0x3f | 0x40 | 0x43 | 0x4b..=0x7e | 0x80..=0xff)
}

/// One IPP message: a request or a response.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Message {
    /// The IPP version, major then minor, such as `(1, 1)` or `(2, 0)`.
    /// Whether a version is supported is up to world code.
    pub version: (u8, u8),
    /// The operation ID in a request, or the status code in a response.
    /// The bytes do not say which, so the reader cannot either.
    pub code: u16,
    /// Chosen by the client and copied into the response. RFC 8011 asks for
    /// 1 to 2^31 - 1, but any value is read and written.
    pub request_id: u32,
    /// The attribute groups, in order.
    pub groups: Vec<Group>,
    /// The bytes after the end tag: the document, if any.
    pub data: Vec<u8>,
}

/// An attribute group: a delimiter tag and the attributes after it. A group
/// may be empty. No two of its attributes may share a name.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Group {
    /// The delimiter tag, such as [`tag::OPERATION_ATTRIBUTES`]. It is
    /// below 0x10 and is never [`tag::END_OF_ATTRIBUTES`].
    pub tag: u8,
    /// The group's attributes, in order.
    pub attributes: Vec<Attribute>,
}

impl Group {
    /// The attribute called `name` in this group.
    pub fn attribute(&self, name: &str) -> Option<&Attribute> {
        self.attributes.iter().find(|a| a.name == name)
    }

    /// The attribute called `name` in this group, to change.
    pub fn attribute_mut(&mut self, name: &str) -> Option<&mut Attribute> {
        self.attributes.iter_mut().find(|a| a.name == name)
    }
}

/// One attribute: a name and one or more values. A collection's members
/// have the same shape.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Attribute {
    /// The attribute's name, such as `"printer-uri"`. RFC 8010 section 3.2
    /// makes a name a keyword. The reader takes 1 to [`MAX_NAME`] bytes of
    /// printable US-ASCII (0x21 to 0x7e), as CUPS does, so a name with a
    /// NUL, a space or a non-ASCII byte is refused by readers and writers.
    pub name: String,
    /// Its values. A read attribute has at least one. More than one is a
    /// "1setOf" attribute, sent as additional values.
    pub values: Vec<Value>,
}

impl Attribute {
    /// An attribute with one value.
    pub fn new(name: impl Into<String>, value: Value) -> Attribute {
        Attribute {
            name: name.into(),
            values: vec![value],
        }
    }
}

/// A dateTime value, laid out as in RFC 2579. Readers and writers refuse
/// a value with a field outside the range its doc gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DateTime {
    /// The year, such as 2026.
    pub year: u16,
    /// The month, 1 to 12.
    pub month: u8,
    /// The day of the month, 1 to 31.
    pub day: u8,
    /// The hour, 0 to 23.
    pub hour: u8,
    /// The minutes, 0 to 59.
    pub minutes: u8,
    /// The seconds, 0 to 60.
    pub seconds: u8,
    /// Tenths of a second, 0 to 9.
    pub deci_seconds: u8,
    /// `b'+'` or `b'-'`: which side of UTC the time zone is on.
    pub direction: u8,
    /// Hours from UTC, 0 to 14. RFC 2579 says 0 to 13, but UTC+14 is in
    /// use, so 14 is taken too.
    pub utc_hours: u8,
    /// Minutes from UTC, 0 to 59.
    pub utc_minutes: u8,
}

/// One attribute value. Each variant is one value tag.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    /// An out-of-band value, tags 0x10 to 0x1f, such as
    /// [`tag::UNSUPPORTED`] or [`tag::NO_VALUE`]. It carries no data; any
    /// bytes sent with it are ignored.
    OutOfBand(u8),
    /// Tag 0x21: a signed 32-bit integer.
    Integer(i32),
    /// Tag 0x22: a boolean, one byte, 0 or 1.
    Boolean(bool),
    /// Tag 0x23: an enum value, such as a printer state. RFC 8011
    /// section 5.1.5 allows 1 to 2^31 - 1; 0 and below are refused by the
    /// reader and writer.
    Enum(i32),
    /// Tag 0x30: bytes with no set format.
    OctetString(Vec<u8>),
    /// Tag 0x31: a date and time.
    DateTime(DateTime),
    /// Tag 0x32: a resolution across and along the feed direction, in
    /// `units` (3 is dots per inch, 4 is dots per centimeter). RFC 8011
    /// section 5.1.16 makes both resolutions positive and the units 3 or 4;
    /// any other is refused by the reader and writer.
    Resolution {
        /// Resolution across the paper path. Must be positive.
        cross_feed: i32,
        /// Resolution along the paper path. Must be positive.
        feed: i32,
        /// 3 for dots per inch or 4 for dots per centimeter.
        units: i8,
    },
    /// Tag 0x33: a range of integers, both ends included.
    Range {
        /// Inclusive lower bound.
        lower: i32,
        /// Inclusive upper bound.
        upper: i32,
    },
    /// Tag 0x35: text with the natural language it is in.
    TextWithLanguage {
        /// Natural language.
        language: String,
        /// Text in that language.
        text: String,
    },
    /// Tag 0x36: a name with the natural language it is in.
    NameWithLanguage {
        /// Natural language.
        language: String,
        /// Name in that language.
        name: String,
    },
    /// Tag 0x41: text in the message's charset.
    Text(String),
    /// Tag 0x42: a name in the message's charset.
    Name(String),
    /// Tag 0x44: a keyword, such as `"one-sided"`.
    Keyword(String),
    /// Tag 0x45: a URI.
    Uri(String),
    /// Tag 0x46: a URI scheme, such as `"ipp"`.
    UriScheme(String),
    /// Tag 0x47: a charset name, such as `"utf-8"`.
    Charset(String),
    /// Tag 0x48: a natural language, such as `"en-us"`.
    NaturalLanguage(String),
    /// Tag 0x49: a media type, such as `"application/pdf"`.
    MimeMediaType(String),
    /// Tag 0x34 to tag 0x37: a collection of member attributes, each with
    /// one or more values.
    Collection(Vec<Attribute>),
    /// Tag 0x7f: an extended type, whose 32-bit tag is the first four bytes
    /// of the value, then its data.
    Extension {
        /// Extended type tag.
        tag: u32,
        /// Uninterpreted value bytes.
        data: Vec<u8>,
    },
    /// Any other value tag, with its bytes unread.
    Unknown {
        /// Unrecognized value tag.
        tag: u8,
        /// Uninterpreted value bytes.
        data: Vec<u8>,
    },
}

impl Value {
    /// The value tag this value is written with.
    pub fn tag(&self) -> u8 {
        match self {
            Value::OutOfBand(t) => *t,
            Value::Integer(_) => tag::INTEGER,
            Value::Boolean(_) => tag::BOOLEAN,
            Value::Enum(_) => tag::ENUM,
            Value::OctetString(_) => tag::OCTET_STRING,
            Value::DateTime(_) => tag::DATE_TIME,
            Value::Resolution { .. } => tag::RESOLUTION,
            Value::Range { .. } => tag::RANGE_OF_INTEGER,
            Value::TextWithLanguage { .. } => tag::TEXT_WITH_LANGUAGE,
            Value::NameWithLanguage { .. } => tag::NAME_WITH_LANGUAGE,
            Value::Text(_) => tag::TEXT_WITHOUT_LANGUAGE,
            Value::Name(_) => tag::NAME_WITHOUT_LANGUAGE,
            Value::Keyword(_) => tag::KEYWORD,
            Value::Uri(_) => tag::URI,
            Value::UriScheme(_) => tag::URI_SCHEME,
            Value::Charset(_) => tag::CHARSET,
            Value::NaturalLanguage(_) => tag::NATURAL_LANGUAGE,
            Value::MimeMediaType(_) => tag::MIME_MEDIA_TYPE,
            Value::Collection(_) => tag::BEG_COLLECTION,
            Value::Extension { .. } => tag::EXTENSION,
            Value::Unknown { tag, .. } => *tag,
        }
    }

    /// The string a text, name or character-string value holds.
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::TextWithLanguage { text: s, .. }
            | Value::NameWithLanguage { name: s, .. }
            | Value::Text(s)
            | Value::Name(s)
            | Value::Keyword(s)
            | Value::Uri(s)
            | Value::UriScheme(s)
            | Value::Charset(s)
            | Value::NaturalLanguage(s)
            | Value::MimeMediaType(s) => Some(s),
            _ => None,
        }
    }

    /// The number an integer or enum value holds.
    pub fn as_i32(&self) -> Option<i32> {
        match self {
            Value::Integer(n) | Value::Enum(n) => Some(*n),
            _ => None,
        }
    }
}

/// Why IPP bytes or a value are refused.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The value cannot be written without changing it.
    Unwritable,
    /// The attribute section runs past [`MAX_HEAD`] bytes.
    TooLong,
    /// A name or value length field is above [`MAX_FIELD`], so it is
    /// negative.
    Length(u16),
    /// An attribute came before any group's delimiter tag.
    NoGroup,
    /// An additional value (a name length of 0) came with no attribute
    /// before it in its group.
    NoAttribute,
    /// The value for this tag has the wrong length or content, such as an
    /// integer that is not 4 bytes, a string that is not UTF-8, an enum of
    /// 0, or a month of 13.
    BadValue(u8),
    /// An attribute or member name is empty where one is needed, longer
    /// than [`MAX_NAME`], or not printable US-ASCII.
    BadName,
    /// A group starts with delimiter tag 0x00, which RFC 8010 section 3.5.1
    /// reserves.
    ReservedGroup,
    /// A collection is malformed: a member with no value, a value with no
    /// member name, a name where none belongs, a member name or end tag
    /// outside a collection, an empty member name with no value before or
    /// after it, or a collection with no end.
    Collection,
    /// Collections nest deeper than [`MAX_DEPTH`].
    TooDeep,
    /// Two attributes in one group have the same name. RFC 8011 calls
    /// such a group malformed and recommends refusing it.
    Duplicate,
    /// The input ends before the end-of-attributes tag.
    Truncated,
    /// Bytes follow the end-of-attributes tag when reading a [`Header`].
    Trailing,
    /// A [`Message`] document is longer than [`MAX_DOCUMENT`].
    DocumentTooLong,
    /// A complete head's attributes were refused. [`Head`] gives this as
    /// an item, with the request ID to echo in a
    /// [`status::CLIENT_ERROR_BAD_REQUEST`] response.
    BadRequest {
        /// The ID of the request whose head was refused.
        request_id: u32,
        /// Why the attributes were refused.
        error: Box<Error>,
    },
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Unwritable => f.write_str("value cannot be written without changing it"),
            Error::TooLong => write!(f, "the attribute section is longer than {MAX_HEAD} bytes"),
            Error::Length(n) => write!(f, "length field {n:#06x} is negative"),
            Error::NoGroup => f.write_str("an attribute comes before any group tag"),
            Error::NoAttribute => f.write_str("an additional value has no attribute before it"),
            Error::BadValue(t) => write!(f, "a value with tag {t:#04x} is malformed"),
            Error::BadName => f.write_str("a name is not 1 to 255 bytes of printable US-ASCII"),
            Error::ReservedGroup => f.write_str("a group has the reserved tag 0x00"),
            Error::Collection => f.write_str("a collection is malformed"),
            Error::TooDeep => write!(f, "collections nest deeper than {MAX_DEPTH}"),
            Error::Duplicate => f.write_str("two attributes in one group have the same name"),
            Error::Truncated => f.write_str("IPP head ended early"),
            Error::Trailing => f.write_str("bytes follow the IPP head"),
            Error::DocumentTooLong => write!(f, "document exceeds {MAX_DOCUMENT} bytes"),
            Error::BadRequest { request_id, .. } => {
                write!(f, "IPP request {request_id} is malformed")
            }
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::BadRequest { error, .. } => Some(&**error),
            _ => None,
        }
    }
}

/// Why [`Head`] cannot go on: the attribute section's framing is lost.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FrameError {
    /// The attribute section runs past the head limit.
    TooLong,
    /// A name or value length field is above [`MAX_FIELD`], so it is
    /// negative.
    Length(u16),
}

impl std::fmt::Display for FrameError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        Error::from(*self).fmt(f)
    }
}

impl std::error::Error for FrameError {}

impl From<FrameError> for Error {
    fn from(e: FrameError) -> Error {
        match e {
            FrameError::TooLong => Error::TooLong,
            FrameError::Length(n) => Error::Length(n),
        }
    }
}

impl Message {
    /// A request for `operation`, IPP 1.1, with the two operation
    /// attributes every request starts with: `attributes-charset`
    /// (`utf-8`) and `attributes-natural-language` (`en`).
    pub fn request(operation: u16, request_id: u32) -> Message {
        Message {
            version: (1, 1),
            code: operation,
            request_id,
            groups: vec![standard_operation_group()],
            data: Vec::new(),
        }
    }

    /// A response to this request with `status`, the same version and
    /// request ID, and the two operation attributes every response starts
    /// with. When the request's version is not supported, RFC 8011 section
    /// 4.1.8 asks for the supported version closest to it: set
    /// [`Message::version`] on the response, as in
    /// `reply.version = (2, 0)`.
    pub fn response(&self, status: u16) -> Message {
        Message {
            version: self.version,
            code: status,
            request_id: self.request_id,
            groups: vec![standard_operation_group()],
            data: Vec::new(),
        }
    }

    /// Adds `attribute` to the last group if it has tag `group`, and
    /// otherwise to a new group with that tag at the end. Operation
    /// attributes are the exception: RFC 8011 section 4.1.4 has one
    /// operation group, first, so they go to the first group with
    /// [`tag::OPERATION_ATTRIBUTES`], or to a new one at the start.
    pub fn add(&mut self, group: u8, attribute: Attribute) {
        if group == tag::OPERATION_ATTRIBUTES {
            match self.group_mut(group) {
                Some(g) => g.attributes.push(attribute),
                None => self.groups.insert(
                    0,
                    Group {
                        tag: group,
                        attributes: vec![attribute],
                    },
                ),
            }
            return;
        }
        match self.groups.last_mut() {
            Some(g) if g.tag == group => g.attributes.push(attribute),
            _ => self.groups.push(Group {
                tag: group,
                attributes: vec![attribute],
            }),
        }
    }

    /// The first group with tag `group`.
    pub fn group(&self, group: u8) -> Option<&Group> {
        self.groups.iter().find(|g| g.tag == group)
    }

    /// The first group with tag `group`, to change.
    pub fn group_mut(&mut self, group: u8) -> Option<&mut Group> {
        self.groups.iter_mut().find(|g| g.tag == group)
    }

    /// The first attribute called `name` in a group with tag `group`.
    pub fn attribute(&self, group: u8, name: &str) -> Option<&Attribute> {
        self.groups
            .iter()
            .filter(|g| g.tag == group)
            .flat_map(|g| &g.attributes)
            .find(|a| a.name == name)
    }
}

fn standard_operation_group() -> Group {
    Group {
        tag: tag::OPERATION_ATTRIBUTES,
        attributes: vec![
            Attribute::new("attributes-charset", Value::Charset("utf-8".into())),
            Attribute::new(
                "attributes-natural-language",
                Value::NaturalLanguage("en".into()),
            ),
        ],
    }
}

/// The largest document [`Message`] reads or writes: 64 MiB. This is a
/// world policy, not a wire length field. After [`Head`], streaming worlds
/// choose their own document budget with [`fictionet::stdlib::codec::Collect`].
pub const MAX_DOCUMENT: usize = 64 * 1024 * 1024;

/// An IPP message through its end-of-attributes tag, without document data.
///
/// [`Wire`] reads and writes exactly this head.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Header {
    /// The major and minor IPP version.
    pub version: (u8, u8),
    /// The operation ID or status code.
    pub code: u16,
    /// The client's request ID, also used in its response.
    pub request_id: u32,
    /// Attribute groups in wire order.
    pub groups: Vec<Group>,
}

impl From<Message> for Header {
    /// Takes the fixed header and attributes, discarding document data.
    fn from(message: Message) -> Self {
        Self {
            version: message.version,
            code: message.code,
            request_id: message.request_id,
            groups: message.groups,
        }
    }
}

impl Header {
    /// Attaches document bytes to this head. Writing the returned message
    /// checks the document against [`MAX_DOCUMENT`].
    pub fn with_document(self, data: Vec<u8>) -> Message {
        Message {
            version: self.version,
            code: self.code,
            request_id: self.request_id,
            groups: self.groups,
            data,
        }
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a complete HTTP body: the head and all following document
    /// bytes. Refuses incomplete or invalid heads, heads over [`MAX_HEAD`],
    /// and documents over [`MAX_DOCUMENT`].
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let end = scan_head(bytes, &mut 0, MAX_HEAD)?.ok_or(Error::Truncated)?;
        let (bytes, data) = bytes.split_at_checked(end).ok_or(Error::Truncated)?;
        let (fixed, body) = bytes.split_first_chunk().ok_or(Error::Truncated)?;
        let header = head(fixed, body)?;
        if data.len() > MAX_DOCUMENT {
            return Err(Error::DocumentTooLong);
        }
        Ok(header.with_document(data.to_vec()))
    }

    /// Appends a complete body. Refuses the heads listed by
    /// [`Header::write`] and documents over [`MAX_DOCUMENT`].
    /// Refusal leaves `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.data.len() > MAX_DOCUMENT {
            return Err(Error::Unwritable);
        }
        write_head(self.version, self.code, self.request_id, &self.groups, out)?;
        out.extend_from_slice(&self.data);
        Ok(())
    }
}

impl Wire for Header {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one head through its end tag. Refuses trailing document bytes,
    /// incomplete records, negative lengths, invalid attributes, duplicate
    /// names, oversized heads, and collections deeper than [`MAX_DEPTH`].
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let end = scan_head(bytes, &mut 0, MAX_HEAD)?.ok_or(Error::Truncated)?;
        if end != bytes.len() {
            return Err(Error::Trailing);
        }
        let (fixed, body) = bytes.split_first_chunk().ok_or(Error::Truncated)?;
        head(fixed, body)
    }

    /// Appends a complete head. Refuses invalid tags, names, empty value
    /// lists, duplicate attributes, out-of-range scalars, oversized fields
    /// or heads, and collections deeper than [`MAX_DEPTH`]. Stages at most
    /// [`MAX_HEAD`] bytes and one scalar of at most [`MAX_FIELD`] bytes.
    /// Returns [`Error::Unwritable`] without changing `out` on refusal.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        write_head(self.version, self.code, self.request_id, &self.groups, out)
    }
}

fn write_head(
    version: (u8, u8),
    code: u16,
    request_id: u32,
    groups: &[Group],
    out: &mut Vec<u8>,
) -> Result<(), Error> {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&[version.0, version.1]);
    bytes.extend_from_slice(&code.to_be_bytes());
    bytes.extend_from_slice(&request_id.to_be_bytes());
    for group in groups {
        if group.tag == 0 || group.tag >= 0x10 || group.tag == tag::END_OF_ATTRIBUTES {
            return Err(Error::Unwritable);
        }
        head_room(&bytes, 1)?;
        bytes.push(group.tag);
        let mut names = BTreeSet::new();
        for attribute in &group.attributes {
            if !is_name(attribute.name.as_bytes())
                || attribute.values.is_empty()
                || !names.insert(&attribute.name)
            {
                return Err(Error::Unwritable);
            }
            for (i, value) in attribute.values.iter().enumerate() {
                let name = if i == 0 {
                    attribute.name.as_bytes()
                } else {
                    b""
                };
                write_value(&mut bytes, name, value, 0)?;
            }
        }
    }
    bytes.push(tag::END_OF_ATTRIBUTES);
    out.extend_from_slice(&bytes);
    Ok(())
}

// Leave room for the final end-of-attributes tag throughout encoding.
fn head_room(out: &[u8], n: usize) -> Result<(), Error> {
    if out.len().checked_add(n).is_none_or(|end| end >= MAX_HEAD) {
        return Err(Error::Unwritable);
    }
    Ok(())
}

fn put(out: &mut Vec<u8>, tag: u8, name: &[u8], value: &[u8]) -> Result<(), Error> {
    if name.len() > MAX_NAME || value.len() > MAX_FIELD {
        return Err(Error::Unwritable);
    }
    let size = 5usize
        .checked_add(name.len())
        .and_then(|n| n.checked_add(value.len()))
        .ok_or(Error::Unwritable)?;
    head_room(out, size)?;
    out.push(tag);
    out.extend_from_slice(&(name.len() as u16).to_be_bytes());
    out.extend_from_slice(name);
    out.extend_from_slice(&(value.len() as u16).to_be_bytes());
    out.extend_from_slice(value);
    Ok(())
}

fn write_value(out: &mut Vec<u8>, name: &[u8], v: &Value, depth: usize) -> Result<(), Error> {
    if !in_range(v) {
        return Err(Error::Unwritable);
    }
    match v {
        Value::Collection(members) => {
            if depth >= MAX_DEPTH {
                return Err(Error::Unwritable);
            }
            put(out, tag::BEG_COLLECTION, name, &[])?;
            for member in members {
                if !is_name(member.name.as_bytes()) || member.values.is_empty() {
                    return Err(Error::Unwritable);
                }
                put(out, tag::MEMBER_ATTR_NAME, &[], member.name.as_bytes())?;
                for value in &member.values {
                    write_value(out, &[], value, depth + 1)?;
                }
            }
            put(out, tag::END_COLLECTION, &[], &[])
        }
        Value::OutOfBand(t) => {
            if !(0x10..=0x1f).contains(t) {
                return Err(Error::Unwritable);
            }
            put(out, *t, name, &[])
        }
        Value::Integer(n) | Value::Enum(n) => put(out, v.tag(), name, &n.to_be_bytes()),
        Value::Boolean(b) => put(out, v.tag(), name, &[u8::from(*b)]),
        Value::OctetString(b) => put(out, v.tag(), name, b),
        Value::DateTime(d) => {
            let y = d.year.to_be_bytes();
            put(
                out,
                v.tag(),
                name,
                &[
                    y[0],
                    y[1],
                    d.month,
                    d.day,
                    d.hour,
                    d.minutes,
                    d.seconds,
                    d.deci_seconds,
                    d.direction,
                    d.utc_hours,
                    d.utc_minutes,
                ],
            )
        }
        Value::Resolution {
            cross_feed,
            feed,
            units,
        } => {
            let mut b = cross_feed.to_be_bytes().to_vec();
            b.extend_from_slice(&feed.to_be_bytes());
            b.push(*units as u8);
            put(out, v.tag(), name, &b)
        }
        Value::Range { lower, upper } => {
            let mut b = lower.to_be_bytes().to_vec();
            b.extend_from_slice(&upper.to_be_bytes());
            put(out, v.tag(), name, &b)
        }
        Value::TextWithLanguage { language, text: s }
        | Value::NameWithLanguage { language, name: s } => {
            let size = language.len().saturating_add(s.len()).saturating_add(4);
            if size > MAX_FIELD {
                return Err(Error::Unwritable);
            }
            let mut b = Vec::with_capacity(size);
            b.extend_from_slice(&(language.len() as u16).to_be_bytes());
            b.extend_from_slice(language.as_bytes());
            b.extend_from_slice(&(s.len() as u16).to_be_bytes());
            b.extend_from_slice(s.as_bytes());
            put(out, v.tag(), name, &b)
        }
        Value::Text(s)
        | Value::Name(s)
        | Value::Keyword(s)
        | Value::Uri(s)
        | Value::UriScheme(s)
        | Value::Charset(s)
        | Value::NaturalLanguage(s)
        | Value::MimeMediaType(s) => put(out, v.tag(), name, s.as_bytes()),
        Value::Extension { tag: t, data } => {
            if data.len() > MAX_FIELD - 4 {
                return Err(Error::Unwritable);
            }
            let mut b = t.to_be_bytes().to_vec();
            b.extend_from_slice(data);
            put(out, v.tag(), name, &b)
        }
        Value::Unknown { tag: t, data } => {
            if !is_unknown_tag(*t) {
                return Err(Error::Unwritable);
            }
            put(out, *t, name, data)
        }
    }
}

/// Reads one IPP head item, then returns [`Step::End`] unconditionally.
///
/// All document bytes remain unread for [`fictionet::stdlib::codec::Stream::swap`]
/// into a [`fictionet::stdlib::codec::Collect`] with [`MAX_DOCUMENT`] or a world's
/// smaller named limit. The enclosing HTTP body supplies EOF.
///
/// Capacity is the head limit, including the fixed header and end tag.
/// Incomplete heads return [`Step::Need`], so the stream reports truncation
/// at EOF. Empty input at EOF is a clean end with no item. Invalid length
/// fields and over-limit heads end the stream. Attribute errors, including
/// over-long names, are [`Error::BadRequest`] items carrying the request ID; the
/// document boundary remains known. No input bytes are retained.
///
/// After a framing failure or truncation, no head bytes have been consumed.
/// Once eight bytes have arrived, bytes `4..8` of
/// [`fictionet::stdlib::codec::Stream::unread`] hold the request ID in big-endian order.
/// Echo that ID in a [`status::CLIENT_ERROR_BAD_REQUEST`] response, as
/// RFC 8011 section 4.1.2 requires. For a complete head, use the request ID
/// in the [`Header`] or [`Error::BadRequest`] item instead.
///
/// ```
/// use fictionet::stdlib::{codec::{Collect, Stream, Wire, finish, pump}, protocols::ipp::{Head, MAX_DOCUMENT}};
/// use core::convert::Infallible;
///
/// struct Document(Vec<u8>);
/// impl Wire for Document {
///     type ParseError = Infallible;
///     type WriteError = Infallible;
///     /// Copies bytes unchanged. The collector bounds their length. Refuses no bytes.
///     fn parse(bytes: &[u8]) -> Result<Self, Infallible> { Ok(Self(bytes.to_vec())) }
///     /// Appends bytes unchanged. Refuses no values.
///     fn write(&self, out: &mut Vec<u8>) -> Result<(), Infallible> {
///         out.extend_from_slice(&self.0);
///         Ok(())
///     }
/// }
/// let input = b"\x01\x01\0\x02\0\0\0\x07\x03document";
/// let mut stream = Stream::new(Head::new());
/// let accepted = pump(&mut stream, input, |head| {
///     assert_eq!(head.unwrap().request_id, 7);
/// }).unwrap();
/// assert!(stream.is_done());
/// let mut document = stream.swap(Collect::<Document>::new(MAX_DOCUMENT));
/// pump(&mut document, &input[accepted..], |_| unreachable!()).unwrap();
/// // HTTP signals the end of its body.
/// finish(&mut document, |Document(bytes)| assert_eq!(bytes, b"document")).unwrap();
/// ```
#[derive(Clone, Debug)]
pub struct Head {
    head_limit: usize,
    scanned: usize,
    done: bool,
}

impl Head {
    /// Reads heads up to [`MAX_HEAD`].
    pub fn new() -> Self {
        Self::with_limit(MAX_HEAD)
    }

    /// Sets the head limit, including the end tag, clamped from
    /// `HEADER_LEN + 1` through [`MAX_HEAD`].
    pub fn with_limit(head_limit: usize) -> Self {
        Self {
            head_limit: head_limit.clamp(HEADER_LEN + 1, MAX_HEAD),
            scanned: 0,
            done: false,
        }
    }

    /// The largest head, including the fixed header and end tag.
    pub fn head_limit(&self) -> usize {
        self.head_limit
    }
}

impl Default for Head {
    fn default() -> Self {
        Self::new()
    }
}

impl Decode for Head {
    type Item = Result<Header, Error>;
    type Error = FrameError;
    const NAME: &'static str = "IPP";

    fn capacity(&self) -> usize {
        self.head_limit
    }

    fn decode(&mut self, input: &[u8], _eof: bool) -> Result<Step<Self::Item>, FrameError> {
        if self.done {
            return Ok(Step::End);
        }
        let Some(end) = scan_head(input, &mut self.scanned, self.head_limit)? else {
            return Ok(Step::Need);
        };
        let Some(bytes) = input.get(..end) else {
            return Ok(Step::Need);
        };
        let Some((fixed, body)) = bytes.split_first_chunk::<HEADER_LEN>() else {
            return Ok(Step::Need);
        };
        let request_id = u32::from_be_bytes([fixed[4], fixed[5], fixed[6], fixed[7]]);
        self.done = true;
        let item = head(fixed, body).map_err(|error| Error::BadRequest {
            request_id,
            error: Box::new(error),
        });
        Ok(Step::Item(item, end))
    }
}

// Only the scan cursor survives Need. Every complete record is visited once.
// Reserve space for the end tag. Name validity is checked by head() once
// the complete attribute section and its document boundary are known.
fn scan_head(bytes: &[u8], pos: &mut usize, limit: usize) -> Result<Option<usize>, FrameError> {
    if bytes.len() < HEADER_LEN {
        return Ok(None);
    }
    *pos = (*pos).max(HEADER_LEN);
    while let Some((record, end)) = record_prefix(bytes, *pos, limit)? {
        if matches!(record, Record::Delimiter(tag::END_OF_ATTRIBUTES)) {
            return Ok(Some(end));
        }
        *pos = end;
    }
    Ok(None)
}

// Borrow one complete record, reserving room for the final end tag.
// Check each known boundary before waiting for the next length or payload.
fn record_prefix(
    bytes: &[u8],
    p: usize,
    limit: usize,
) -> Result<Option<(Record<'_>, usize)>, FrameError> {
    let Some(&tag) = bytes.get(p) else {
        return Ok(None);
    };
    let next = p.checked_add(1).ok_or(FrameError::TooLong)?;
    if next > limit {
        return Err(FrameError::TooLong);
    }
    if tag < 0x10 {
        if tag != tag::END_OF_ATTRIBUTES && next >= limit {
            return Err(FrameError::TooLong);
        }
        return Ok(Some((Record::Delimiter(tag), next)));
    }
    let name_start = p.checked_add(3).ok_or(FrameError::TooLong)?;
    if name_start >= limit {
        return Err(FrameError::TooLong);
    }
    let Some(n) = len_at(bytes, next)? else {
        return Ok(None);
    };
    let at = name_start.checked_add(n).ok_or(FrameError::TooLong)?;
    let value_start = at.checked_add(2).ok_or(FrameError::TooLong)?;
    if value_start >= limit {
        return Err(FrameError::TooLong);
    }
    let Some(v) = len_at(bytes, at)? else {
        return Ok(None);
    };
    let end = value_start.checked_add(v).ok_or(FrameError::TooLong)?;
    if end >= limit {
        return Err(FrameError::TooLong);
    }
    if bytes.len() < end {
        return Ok(None);
    }
    Ok(Some((
        Record::Value {
            tag,
            name: &bytes[name_start..at],
            value: &bytes[value_start..end],
        },
        end,
    )))
}

/// Reads a length field at `i`: `None` if its bytes have not come.
fn len_at(b: &[u8], i: usize) -> Result<Option<usize>, FrameError> {
    match b.get(i..i.saturating_add(2)) {
        Some(&[hi, lo]) => {
            let n = u16::from_be_bytes([hi, lo]);
            if usize::from(n) > MAX_FIELD {
                Err(FrameError::Length(n))
            } else {
                Ok(Some(usize::from(n)))
            }
        }
        _ => Ok(None),
    }
}

/// One record of the attribute section.
enum Record<'a> {
    Delimiter(u8),
    Value {
        tag: u8,
        name: &'a [u8],
        value: &'a [u8],
    },
}

/// The records of an attribute section whose lengths [`scan_head`] has checked.
struct Records<'a> {
    b: &'a [u8],
    pos: usize,
}

impl<'a> Records<'a> {
    fn next(&mut self) -> Result<Option<Record<'a>>, FrameError> {
        let Some((record, end)) = record_prefix(self.b, self.pos, self.b.len())? else {
            return Ok(None);
        };
        self.pos = end;
        Ok(Some(record))
    }
}

/// Reads a fixed header and an attribute section through its end tag,
/// whose lengths [`scan_head`] has checked.
fn head(fixed: &[u8; HEADER_LEN], body: &[u8]) -> Result<Header, Error> {
    let mut records = Records { b: body, pos: 0 };
    let mut groups: Vec<Group> = Vec::new();
    // The names in the current group, to find one used twice. A BTreeSet
    // keeps the check free of the random keys a HashSet would draw.
    let mut names: BTreeSet<&[u8]> = BTreeSet::new();
    while let Some(r) = records.next()? {
        match r {
            Record::Delimiter(tag::END_OF_ATTRIBUTES) => break,
            Record::Delimiter(0) => return Err(Error::ReservedGroup),
            Record::Delimiter(t) => {
                groups.push(Group {
                    tag: t,
                    attributes: Vec::new(),
                });
                names.clear();
            }
            Record::Value { tag, name, value } => {
                let group = groups.last_mut().ok_or(Error::NoGroup)?;
                if name.is_empty() {
                    let attribute = group.attributes.last_mut().ok_or(Error::NoAttribute)?;
                    attribute
                        .values
                        .push(read_value(tag, value, &mut records, 0)?);
                } else {
                    if !names.insert(name) {
                        return Err(Error::Duplicate);
                    }
                    let name = utf8_name(name)?;
                    let v = read_value(tag, value, &mut records, 0)?;
                    group.attributes.push(Attribute {
                        name,
                        values: vec![v],
                    });
                }
            }
        }
    }
    Ok(Header {
        version: (fixed[0], fixed[1]),
        code: u16::from_be_bytes([fixed[2], fixed[3]]),
        request_id: u32::from_be_bytes([fixed[4], fixed[5], fixed[6], fixed[7]]),
        groups,
    })
}

/// Whether `b` is an attribute or member name this module reads and writes:
/// 1 to [`MAX_NAME`] bytes of printable US-ASCII.
fn is_name(b: &[u8]) -> bool {
    (1..=MAX_NAME).contains(&b.len()) && b.iter().all(|c| (0x21..=0x7e).contains(c))
}

fn utf8_name(b: &[u8]) -> Result<String, Error> {
    if !is_name(b) {
        return Err(Error::BadName);
    }
    String::from_utf8(b.to_vec()).map_err(|_| Error::BadName)
}

/// Whether a value with a fixed layout is in the ranges RFC 8011 and
/// RFC 2579 give. Every other value is.
fn in_range(v: &Value) -> bool {
    match v {
        Value::Enum(n) => *n >= 1,
        Value::Resolution {
            cross_feed,
            feed,
            units,
        } => *cross_feed > 0 && *feed > 0 && matches!(units, 3 | 4),
        Value::DateTime(d) => {
            (1..=12).contains(&d.month)
                && (1..=31).contains(&d.day)
                && d.hour <= 23
                && d.minutes <= 59
                && d.seconds <= 60
                && d.deci_seconds <= 9
                && matches!(d.direction, b'+' | b'-')
                && d.utc_hours <= 14
                && d.utc_minutes <= 59
        }
        _ => true,
    }
}

/// Reads one value. A collection takes its members from `records`; `depth`
/// is how many collections hold this value, so recursion stops at
/// [`MAX_DEPTH`].
fn read_value(t: u8, v: &[u8], records: &mut Records<'_>, depth: usize) -> Result<Value, Error> {
    let value = read_one(t, v, records, depth)?;
    if in_range(&value) {
        Ok(value)
    } else {
        Err(Error::BadValue(t))
    }
}

fn read_one(t: u8, v: &[u8], records: &mut Records<'_>, depth: usize) -> Result<Value, Error> {
    let bad = || Error::BadValue(t);
    let s = |b: &[u8]| String::from_utf8(b.to_vec()).map_err(|_| bad());
    let i32_at = |i: usize| i32::from_be_bytes([v[i], v[i + 1], v[i + 2], v[i + 3]]);
    Ok(match t {
        tag::MEMBER_ATTR_NAME | tag::END_COLLECTION => return Err(Error::Collection),
        tag::BEG_COLLECTION => {
            if depth >= MAX_DEPTH {
                return Err(Error::TooDeep);
            }
            Value::Collection(read_members(records, depth + 1)?)
        }
        0x10..=0x1f => Value::OutOfBand(t),
        tag::INTEGER | tag::ENUM => {
            if v.len() != 4 {
                return Err(bad());
            }
            if t == tag::INTEGER {
                Value::Integer(i32_at(0))
            } else {
                Value::Enum(i32_at(0))
            }
        }
        tag::BOOLEAN => match v {
            [0] => Value::Boolean(false),
            [1] => Value::Boolean(true),
            _ => return Err(bad()),
        },
        tag::OCTET_STRING => Value::OctetString(v.to_vec()),
        tag::DATE_TIME => {
            let &[
                y0,
                y1,
                month,
                day,
                hour,
                minutes,
                seconds,
                deci_seconds,
                direction,
                utc_hours,
                utc_minutes,
            ] = v
            else {
                return Err(bad());
            };
            Value::DateTime(DateTime {
                year: u16::from_be_bytes([y0, y1]),
                month,
                day,
                hour,
                minutes,
                seconds,
                deci_seconds,
                direction,
                utc_hours,
                utc_minutes,
            })
        }
        tag::RESOLUTION => {
            if v.len() != 9 {
                return Err(bad());
            }
            Value::Resolution {
                cross_feed: i32_at(0),
                feed: i32_at(4),
                units: v[8] as i8,
            }
        }
        tag::RANGE_OF_INTEGER => {
            if v.len() != 8 {
                return Err(bad());
            }
            Value::Range {
                lower: i32_at(0),
                upper: i32_at(4),
            }
        }
        tag::TEXT_WITH_LANGUAGE | tag::NAME_WITH_LANGUAGE => {
            let (language, rest) = counted(v).ok_or_else(bad)?;
            let (text, rest) = counted(rest).ok_or_else(bad)?;
            if !rest.is_empty() {
                return Err(bad());
            }
            let (language, text) = (s(language)?, s(text)?);
            if t == tag::TEXT_WITH_LANGUAGE {
                Value::TextWithLanguage { language, text }
            } else {
                Value::NameWithLanguage {
                    language,
                    name: text,
                }
            }
        }
        tag::TEXT_WITHOUT_LANGUAGE => Value::Text(s(v)?),
        tag::NAME_WITHOUT_LANGUAGE => Value::Name(s(v)?),
        tag::KEYWORD => Value::Keyword(s(v)?),
        tag::URI => Value::Uri(s(v)?),
        tag::URI_SCHEME => Value::UriScheme(s(v)?),
        tag::CHARSET => Value::Charset(s(v)?),
        tag::NATURAL_LANGUAGE => Value::NaturalLanguage(s(v)?),
        tag::MIME_MEDIA_TYPE => Value::MimeMediaType(s(v)?),
        tag::EXTENSION => {
            let (&[a, b, c, d], data) = (v.first_chunk::<4>().ok_or_else(bad)?, &v[4..]);
            Value::Extension {
                tag: u32::from_be_bytes([a, b, c, d]),
                data: data.to_vec(),
            }
        }
        _ => Value::Unknown {
            tag: t,
            data: v.to_vec(),
        },
    })
}

/// A 2-byte length and that many bytes, then the rest.
fn counted(b: &[u8]) -> Option<(&[u8], &[u8])> {
    let (&[hi, lo], rest) = (b.first_chunk::<2>()?, &b[2..]);
    let n = usize::from(u16::from_be_bytes([hi, lo]));
    if rest.len() < n {
        None
    } else {
        Some(rest.split_at(n))
    }
}

/// Reads a collection's members, after its begCollection, up to and
/// including its endCollection. A member's later values come either with
/// no memberAttrName before them, as CUPS writes them, or after a
/// memberAttrName with an empty value, as RFC 8010 section 3.1.7 says.
fn read_members(records: &mut Records<'_>, depth: usize) -> Result<Vec<Attribute>, Error> {
    let mut members: Vec<Attribute> = Vec::new();
    // Whether an empty memberAttrName has said another value comes next.
    let mut more = false;
    loop {
        let Some(Record::Value {
            tag: t,
            name,
            value,
        }) = records.next()?
        else {
            return Err(Error::Collection);
        };
        if !name.is_empty() {
            return Err(Error::Collection);
        }
        if (t == tag::END_COLLECTION || t == tag::MEMBER_ATTR_NAME)
            && (more || members.last().is_some_and(|m| m.values.is_empty()))
        {
            return Err(Error::Collection);
        }
        match t {
            tag::END_COLLECTION => return Ok(members),
            tag::MEMBER_ATTR_NAME if value.is_empty() => {
                if members.is_empty() {
                    return Err(Error::Collection);
                }
                more = true;
            }
            tag::MEMBER_ATTR_NAME => members.push(Attribute {
                name: utf8_name(value)?,
                values: Vec::new(),
            }),
            _ => {
                let member = members.last_mut().ok_or(Error::Collection)?;
                member.values.push(read_value(t, value, records, depth)?);
                more = false;
            }
        }
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        Attribute, Error, FrameError, Head, Header, MAX_DOCUMENT, MAX_FIELD, MAX_HEAD, Message,
        Value, tag,
    };
    use fictionet::stdlib::codec::{Decode, Fail, Step, Stream, Wire};
    use fictionet::stdlib::test_support::{assert_write, chunks, decode_all, decode_chunks};

    /// Semantic branches reached by one input.
    #[derive(Debug, Default, PartialEq, Eq)]
    pub struct Reach {
        /// Heads refused by the 64-byte limit.
        pub head_too_long: usize,
        /// Documents refused after a complete head.
        pub document_too_long: usize,
        /// Attribute errors that preserve the request ID.
        pub bad_requests: usize,
    }

    /// Checks everything the fuzz target checks, for one buffer.
    /// The fuzz target is exactly this call.
    pub fn check(data: &[u8]) -> Reach {
        let mut reach = Reach::default();
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Head::new()),
                chunks(data, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * MAX_HEAD)
            ),
            decode_all(Head::new, data)
        );
        let limited = decode_all(|| Head::with_limit(64), data);
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Head::with_limit(64)),
                chunks(data, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 128)
            ),
            limited
        );
        let (_, limited_failure) = limited;
        if limited_failure == Some(Fail::Protocol(FrameError::TooLong)) {
            reach.head_too_long += 1;
        }
        if let Ok(value) = Header::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Message::parse(data) {
            assert_write(&value).unwrap();
        }
        let (items, failure) = decode_all(Head::new, data);
        match Message::parse(data) {
            Ok(message) => {
                assert_eq!((items, failure), (vec![Ok(Header::from(message))], None));
            }
            Err(Error::DocumentTooLong) => {
                let Ok(Step::Item(Ok(header), used)) = Head::new().decode(data, false) else {
                    panic!("document limit without a complete head");
                };
                assert!(data.len() - used > MAX_DOCUMENT);
                let end = super::scan_head(data, &mut 0, MAX_HEAD).unwrap().unwrap();
                assert_eq!(header, Header::parse(&data[..end]).unwrap());
                reach.document_too_long += 1;
                assert_eq!((items, failure), (vec![Ok(header)], None));
            }
            Err(Error::Truncated) => {
                assert!(items.is_empty());
                assert_eq!(
                    failure,
                    (!data.is_empty()).then_some(Fail::Truncated { unread: data.len() })
                );
            }
            Err(Error::Trailing) => panic!("a message includes its document"),
            Err(Error::Length(n)) => {
                assert!(items.is_empty());
                assert_eq!(failure, Some(Fail::Protocol(FrameError::Length(n))));
            }
            Err(Error::TooLong) => {
                assert!(items.is_empty());
                assert_eq!(failure, Some(Fail::Protocol(FrameError::TooLong)));
            }
            Err(error) => {
                reach.bad_requests += 1;
                let fixed = data.first_chunk::<8>().unwrap();
                let request_id = u32::from_be_bytes([fixed[4], fixed[5], fixed[6], fixed[7]]);
                assert_eq!(
                    (items, failure),
                    (
                        vec![Err(Error::BadRequest {
                            request_id,
                            error: Box::new(error)
                        })],
                        None
                    )
                );
            }
        }
        let mut stream = Stream::new(Head::new());
        assert_eq!(stream.push(data), data.len().min(MAX_HEAD));
        stream.end();
        let item = stream.next();
        if let Some(fixed) = data.first_chunk::<8>() {
            let expected = u32::from_be_bytes([fixed[4], fixed[5], fixed[6], fixed[7]]);
            let request_id = match item {
                Some(Ok(Ok(header))) => {
                    let b = header.to_bytes().unwrap();
                    assert_eq!(Header::parse(&b), Ok(header.clone()));
                    if let Ok(value) = Header::parse(&b) {
                        assert_write(&value).unwrap();
                    }
                    header.request_id
                }
                Some(Ok(Err(Error::BadRequest { request_id, .. }))) => request_id,
                _ => {
                    let fixed = stream.unread().first_chunk::<8>().unwrap();
                    u32::from_be_bytes([fixed[4], fixed[5], fixed[6], fixed[7]])
                }
            };
            assert_eq!(request_id, expected);
        }
        let mut message = Message::request(2, 7);
        message.add(
            tag::JOB_ATTRIBUTES,
            Attribute::new(
                "document",
                Value::OctetString(data.get(..MAX_FIELD + 1).unwrap_or(data).to_vec()),
            ),
        );
        let _ = assert_write(&message);
        let built = Header::from(message);
        let _ = assert_write(&built);
        let mut body = Header {
            version: (1, 1),
            code: 2,
            request_id: 7,
            groups: vec![],
        }
        .to_bytes()
        .unwrap();
        body.extend_from_slice(data.get(..4096).unwrap_or(data));
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Head::with_limit(64)),
                chunks(&body, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 128)
            ),
            decode_all(|| Head::with_limit(64), &body)
        );
        reach
    }
}

