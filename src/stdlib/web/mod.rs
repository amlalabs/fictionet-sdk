//! HTTP: requests, responses, and the HTTP servers as layers.

pub mod httpd;
mod response;
pub use crate::stdlib::protocols::fields::Fields;
pub use response::{Facts, ObservedResponse, Response};
mod request;
pub use request::{Head, Request, Site};
pub use httpd::Body;
