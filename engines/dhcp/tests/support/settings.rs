//! A client configuration written with owned lists, as tests and benches
//! write it, and the arenas it becomes: its octets in a values arena, its
//! explicit defaults and recognized vendor classes in their table arenas,
//! and a scratch arena of the size `layout` asks for.

#![allow(dead_code)]

use fictionet_engine_dhcp::{
    Arenas, Client, ClientConfig, ClientId, Duration, HostContext, Memory, Parameter, Span,
    XidPolicy, layout,
};
use std::vec::Vec;

/// Arenas on the heap.
pub struct Heap;

impl Memory for Heap {
    type Values = Vec<u8>;
    type Defaults = Vec<Parameter>;
    type Vendors = Vec<Span>;
    type Scratch = Vec<u8>;
}

/// The fields of a [`ClientConfig`], lists owned.
#[derive(Clone, Debug)]
pub struct Settings {
    pub htype: u8,
    pub hw_addr: Vec<u8>,
    pub client_id: Option<Vec<u8>>,
    pub prl: Option<Vec<u8>>,
    pub vendor_class: Option<Vec<u8>>,
    pub requested_ip: Option<u32>,
    pub requested_lease: Option<Duration>,
    pub known_server: Option<u32>,
    pub maximum_size: u16,
    pub can_receive_unconfigured_unicast: bool,
    /// A list value names the octets of `values`.
    pub defaults: Vec<Parameter>,
    /// The octets the list values of `defaults` name: the front of the
    /// values arena.
    pub values: Vec<u8>,
    pub host: HostContext,
    pub recognized_vendors: Vec<Vec<u8>>,
    pub acceptable_servers: Option<Vec<u32>>,
    pub required_offer_parameters: Vec<u8>,
    pub minimum_offer_lease: Duration,
    pub collect_milliseconds: u64,
    pub request_attempts: u64,
    pub reboot_fallback: bool,
    pub transaction_identifiers: XidPolicy,
    pub retransmission_identifiers: XidPolicy,
    pub lease_seconds_min: u32,
    pub nak_backoff_milliseconds_max: u64,
}

/// Appends `bytes` to `values`, and names them.
fn put(values: &mut Vec<u8>, bytes: &[u8]) -> Span {
    let span = Span {
        start: values.len(),
        length: bytes.len(),
    };
    values.extend_from_slice(bytes);
    span
}

impl Settings {
    /// The configuration and its arenas.
    pub fn arenas(&self) -> (ClientConfig, Arenas<Heap>) {
        let mut values = self.values.clone();
        let client_id = match &self.client_id {
            Some(id) => ClientId::Octets(put(&mut values, id)),
            None => ClientId::Absent,
        };
        let prl = self.prl.as_ref().map(|p| put(&mut values, p));
        let vendor_class = self.vendor_class.as_ref().map(|v| put(&mut values, v));
        let acceptable_servers = self.acceptable_servers.as_ref().map(|servers| {
            let octets: Vec<u8> = servers.iter().flat_map(|s| s.to_be_bytes()).collect();
            put(&mut values, &octets)
        });
        let required_offer_parameters = put(&mut values, &self.required_offer_parameters);
        let vendors: Vec<Span> = self
            .recognized_vendors
            .iter()
            .map(|v| put(&mut values, v))
            .collect();
        let hlen = u8::try_from(self.hw_addr.len()).unwrap_or(u8::MAX);
        let mut chaddr = [0; 16];
        let n = self.hw_addr.len().min(16);
        chaddr[..n].copy_from_slice(&self.hw_addr[..n]);
        let config = ClientConfig {
            htype: self.htype,
            hlen,
            chaddr,
            client_id,
            prl,
            vendor_class,
            requested_ip: self.requested_ip,
            requested_lease: self.requested_lease,
            known_server: self.known_server,
            maximum_size: self.maximum_size,
            can_receive_unconfigured_unicast: self.can_receive_unconfigured_unicast,
            host: self.host,
            acceptable_servers,
            required_offer_parameters,
            minimum_offer_lease: self.minimum_offer_lease,
            collect_milliseconds: self.collect_milliseconds,
            request_attempts: self.request_attempts,
            reboot_fallback: self.reboot_fallback,
            transaction_identifiers: self.transaction_identifiers,
            retransmission_identifiers: self.retransmission_identifiers,
            lease_seconds_min: self.lease_seconds_min,
            nak_backoff_milliseconds_max: self.nak_backoff_milliseconds_max,
        };
        let scratch = std::vec![0; layout(&config).scratch_bytes];
        let arenas = Arenas {
            values,
            defaults: self.defaults.clone(),
            vendors,
            scratch,
        };
        (config, arenas)
    }

    /// A client on these settings, `None` when [`Client::new`] refuses them.
    pub fn client<B: AsRef<[u8]> + Clone, const OFFERS: usize, const OUT: usize>(
        &self,
    ) -> Option<Client<B, Heap, OFFERS, OUT>> {
        let (config, arenas) = self.arenas();
        Client::new(config, arenas)
    }
}
