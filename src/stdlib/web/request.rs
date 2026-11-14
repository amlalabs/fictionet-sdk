use fictionet::stdlib::protocols::fields::{self, Fields, record_size};

use fictionet::stdlib::protocols::http1::{
    Authority, Error, FieldRef, Target, TargetForm, Version, valid_authority,
};
use fictionet::{Budget, Chunk};
use fictionet_buf::Audit;

/// A handler's request, retaining its head and body storage.
#[derive(Audit)]
pub struct Request {
    /// The request's method, target and fields.
    pub head: Head,
    /// The received body.
    pub body: super::Body,
    /// The selected site and trusted connection metadata.
    #[audit(skip)]
    pub site: Site,
}

/// Routing and connection metadata, independent of client headers.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Site {
    /// The registered site name, or requested host for a fallback; empty before routing.
    pub name: std::sync::Arc<str>,
    /// The name received in the TLS hello.
    pub sni: Option<std::sync::Arc<str>>,
    /// The connection's scheme.
    pub scheme: http::uri::Scheme,
    /// The local connection port.
    pub port: u16,
    /// How routing selected the handler.
    pub routing: super::Routing,
}

impl Site {
    /// Metadata for a connection before a virtual host has been selected.
    /// Construct once per connection and clone for each request.
    pub fn connection(conn: &fictionet::stdlib::network::ConnInfo) -> Self {
        Self {
            name: std::sync::Arc::from(""),
            sni: conn.sni.clone(),
            scheme: if conn.tls {
                http::uri::Scheme::HTTPS
            } else {
                http::uri::Scheme::HTTP
            },
            port: conn.local.map_or(0, |a| a.port()),
            routing: super::Routing::Fallback,
        }
    }
}

