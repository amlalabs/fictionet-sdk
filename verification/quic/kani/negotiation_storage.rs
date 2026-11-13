//! The negotiation decisions allocate nothing.
use super::*;
use crate::counting::{counted_proof, measure};
use crate::packet::{LongHeaderType, LongType};
use crate::version::{QUIC_V1, QUIC_V2};

counted_proof! {
    /// A client reads a Version Negotiation packet, decides how to react,
    /// admits long headers and says what it can decode without allocating.
    /// (A failed check of the server's Version Information allocates the
    /// reason of the error that closes the connection, as every transport
    /// error does.)
    #[kani::unwind(6)]
    fn negotiation_decisions_allocate_nothing() {
        let listed: [u32; 3] = kani::any();
        let payload: [u8; 12] = {
            let mut bytes = [0; 12];
            for (chunk, version) in bytes.chunks_exact_mut(4).zip(listed) {
                chunk.copy_from_slice(&version.to_be_bytes());
            }
            bytes
        };
        let version: u32 = kani::any();
        let reacted: bool = kani::any();
        let ty = match kani::any::<u8>() % 4 {
            0 => LongHeaderType::Initial,
            1 => LongHeaderType::Standard(LongType::ZeroRtt),
            2 => LongHeaderType::Standard(LongType::Handshake),
            _ => LongHeaderType::Retry,
        };
        let supported = [QUIC_V1, QUIC_V2];
        let (client, made) = measure(|| {
            let preference = VersionList::new(&[QUIC_V2, QUIC_V1]).unwrap();
            let client: ClientNegotiation =
                ClientNegotiation::new(QUIC_V1, preference, reacted, TransportParameters::default());
            let lists = |v: u32| payload.chunks_exact(4).any(|x| x == v.to_be_bytes());
            let reaction = client.react(lists, &supported);
            if reacted || listed.contains(&QUIC_V1) {
                assert!(reaction == Reaction::Ignore);
            }
            client
        });
        assert!(made.requested <= 0);
        assert!(made.peak <= 0);
        // A connection holds a client's state boxed, made when it opens.
        let client = Negotiation::Client(Box::new(client));
        let ((), cost) = measure(|| {
            let _ = client.admit(QUIC_V1, ty, version);
            let _ = client.decodable(QUIC_V1);
            let server: Negotiation = Negotiation::server(QUIC_V1);
            let _ = server.admit(version, ty, QUIC_V1);
        });
        assert!(cost.requested <= 0);
        assert!(cost.peak <= 0);
        std::mem::forget(client);
    }
}
