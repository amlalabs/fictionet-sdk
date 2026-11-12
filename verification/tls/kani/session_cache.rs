//! Counts the client session cache's storage: its array of servers paid
//! when it is made, a server's entry paid before it is made, and an
//! evicted server freed before its payment returns, so a cache with room
//! for one server replaces it within that room. Refunds check live bytes
//! at the refund itself.

use core::sync::atomic::{AtomicUsize, Ordering};

use pki_types::{IpAddr, Ipv4Addr, ServerName};

use super::cache::{ServerData, Servers, MAX_TLS13_TICKETS_PER_SERVER};
use crate::budget::{BudgetHandle, BufferBudget};
use crate::msgs::persist;
use crate::NamedGroup;
use crate::counting::{counted_proof, measure, so_far};
use crate::sync::Arc;

struct Room {
    used: AtomicUsize,
    most: AtomicUsize,
    limit: usize,
}

impl BufferBudget for Room {
    fn take(&self, bytes: usize) -> bool {
        let used = self.used.load(Ordering::Relaxed);
        if bytes > self.limit - used {
            return false;
        }
        // Paid before allocating: what is live is already covered.
        assert!(so_far().live <= used);
        self.used.store(used + bytes, Ordering::Relaxed);
        self.most.fetch_max(used + bytes, Ordering::Relaxed);
        true
    }

    fn give_back(&self, bytes: usize) {
        let after = self.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
        assert!(so_far().live <= after);
    }
}

counted_proof! {
    #[kani::unwind(10)]
    fn an_evicted_server_is_freed_before_its_payment_returns() {
        // An address names no heap: a server's entry is its tickets' array.
        let table = size_of::<ServerData>();
        let entry = MAX_TLS13_TICKETS_PER_SERVER * size_of::<persist::Tls13ClientSessionValue>();
        let limit = match kani::any::<u8>() % 3 {
            0 => table - 1,
            1 => table + entry - 1,
            _ => table + entry,
        };
        let room = Arc::new(Room {
            used: AtomicUsize::new(0),
            most: AtomicUsize::new(0),
            limit,
        });
        let account = Some(BudgetHandle::from_shared(room.clone()));
        let first = ServerName::IpAddress(IpAddr::V4(Ipv4Addr::from([192, 0, 2, 1])));
        let second = ServerName::IpAddress(IpAddr::V4(Ipv4Addr::from([192, 0, 2, 2])));
        let ((), cost) = measure(|| {
            let Some(mut servers) = Servers::new(1, account.clone()) else {
                assert_eq!(limit, table - 1);
                assert_eq!(room.used.load(Ordering::Relaxed), 0);
                return;
            };
            servers.edit(&first, |data| data.kx_hint = Some(NamedGroup::X25519));
            let kept = servers.get(&first).is_some();
            assert_eq!(kept, limit == table + entry);
            // The first server goes, and its payment with it, before the
            // second is paid for: it fits in the same room.
            servers.edit(&second, |data| data.kx_hint = Some(NamedGroup::secp256r1));
            assert!(servers.get(&first).is_none());
            assert_eq!(servers.get(&second).is_some(), kept);
            drop(servers);
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert!(cost.peak <= room.most.load(Ordering::Relaxed));
        core::mem::forget((account, room, first, second));
    }
}
