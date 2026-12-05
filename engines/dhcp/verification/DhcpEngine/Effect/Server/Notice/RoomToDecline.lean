import DhcpEngine.Effect.Server.Lib

/-! # `notice::Server::room_to_decline`, the one place proofs read it

`room_to_decline address`: room to record a DHCPDECLINE of `address`: yes
when a pool leases it (`leased`) or a declined row already holds it
(`declined_row`); else yes when fewer rows than `declined_outside_max`
hold addresses outside every pool (`outside_rows`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerCount

variable {M B O D J : Type}

/-- `room_to_decline` of a leased address. -/
theorem room_to_decline_leased (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (a : U32)
    (hl : server.config.leased s.config.pools a = ok true) :
    server.notice.Server.room_to_decline inst s a = ok true := by
  unfold server.notice.Server.room_to_decline
  rw [hl, bind_ok]
  rfl

/-- `room_to_decline` of an address a declined row holds. -/
theorem room_to_decline_held (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (a : U32)
    (sd : Slice server.Declined) (p : Usize)
    (hl : server.config.leased s.config.pools a = ok false)
    (hsd : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      s.arenas.declined = ok sd)
    (hro : server.table.declined_row sd s.declined_len a = ok (some p)) :
    server.notice.Server.room_to_decline inst s a = ok true := by
  unfold server.notice.Server.room_to_decline
  simp only [hl, bind_ok, Bool.false_eq_true, ↓reduceIte, hsd, hro]

/-- `room_to_decline` of another address: whether fewer rows than
`declined_outside_max` hold addresses outside every pool. -/
theorem room_to_decline_outside (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (a : U32)
    (sd : Slice server.Declined) (n : Usize)
    (hl : server.config.leased s.config.pools a = ok false)
    (hsd : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      s.arenas.declined = ok sd)
    (hro : server.table.declined_row sd s.declined_len a = ok none)
    (hn : server.table.outside_rows sd s.declined_len s.config.pools = ok n) :
    server.notice.Server.room_to_decline inst s a = ok (decide (n < s.declined_outside_max)) := by
  unfold server.notice.Server.room_to_decline
  simp only [hl, bind_ok, Bool.false_eq_true, ↓reduceIte, hsd, hro, hn]

end DhcpServerCount
