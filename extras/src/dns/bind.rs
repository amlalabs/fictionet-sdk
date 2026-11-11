//! BIND as a world plays it: the CHAOS-class zone it serves at each name
//! it answers about itself.

use fictionet::stdlib::protocols::dns::rr::rdata::{NS, SOA};
use fictionet::stdlib::protocols::dns::rr::{Name, RData};
use fictionet::stdlib::services::dns::authority::{ChaosZone, ClassAny, ServerConfig};

/// `zone` as BIND serves a CHAOS name: its records, then an SOA and an NS
/// record at its apex, as c, g, i, and m at the root and a local BIND
/// 9.20 answered on 2026-11-02: SOA
/// `<apex> hostmaster.<apex> 0 28800 7200 604800 86400` with TTL 86400,
/// and NS `<apex>` with TTL 0. A name BIND answers with text is
/// [`chaos::txt`](super::chaos::txt) through this, and one without, such
/// as `authors.bind`, an empty zone through this.
pub fn chaos_zone(zone: ChaosZone) -> ChaosZone {
    let apex = zone.apex().clone();
    let hostmaster = Name::from_ascii("hostmaster")
        .and_then(|label| label.append_name(&apex))
        .unwrap_or_else(|_| apex.clone());
    let soa = SOA::new(apex.clone(), hostmaster, 0, 28800, 7200, 604800, 86400);
    zone.record(86400, RData::SOA(soa))
        .record(0, RData::NS(NS(apex)))
}

/// Apply BIND 9.20's QCLASS ANY behavior to a server front.
pub fn server(mut config: ServerConfig) -> ServerConfig {
    config.class_any = ClassAny::FormErr;
    config
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::network::Transport;
    use fictionet::stdlib::protocols::dns::op::{Message, Query, ResponseCode};
    use fictionet::stdlib::protocols::dns::rr::{DNSClass, RecordType};
    use fictionet::stdlib::protocols::dns::{Parsed, Request};
    use fictionet::stdlib::services::dns::authority::{Identity, Step, respond_from_zones};

    #[test]
    fn qclass_any_uses_the_server_policy() {
        let mut message = Message::query();
        let mut query = Query::query(Name::from_ascii("example.").unwrap(), RecordType::A);
        query.set_query_class(DNSClass::ANY);
        message.add_query(query);
        let Parsed::Request(request) = Request::parse(&message.to_vec().unwrap(), Transport::Udp)
        else {
            panic!("a query parses");
        };
        for (config, expected) in [
            (ServerConfig::generic(), ResponseCode::Refused),
            (server(ServerConfig::generic()), ResponseCode::FormErr),
        ]
        .into_iter()
        .chain(super::super::roots::ROOT_LETTERS.iter().map(|letter| {
            let expected = match letter.server.host {
                "c.root-servers.net."
                | "g.root-servers.net."
                | "i.root-servers.net."
                | "m.root-servers.net." => ResponseCode::FormErr,
                _ => ResponseCode::Refused,
            };
            (letter.front(Identity::none()), expected)
        })) {
            let Step::Reply(response) =
                respond_from_zones(&[], &request, &config, &|_, _, _| Step::Silent)
            else {
                panic!("the class is answered");
            };
            assert_eq!(response.message.metadata.response_code, expected);
        }
    }
}
