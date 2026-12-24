import StackProofs.Top.Accept.TcpInTime
import StackProofs.Top.Accept.DialsKept

/-! # TCP's clock and its dials stand between two calls

`TcpStand o s g r` is what the clauses on TCP's time read of the ledger and the records before a call:
TCP's record is not later than the time TCP has, which is not past the clock (`TcpInTime`), and every
connection the program dialled is on the ledger as it was dialled (`DialsKept`). It holds before the
first call (`TcpStand.start`) and one call keeps it (`TcpStand.step`). It reads no native state.

Nothing here is a clause of the whole-stack statement. -/

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {g : Program} {r : Records}

/-- TCP is in time and its dials are kept. -/
structure TcpStand (o : Offsets) (s : Settings) (g : Program) (r : Records) : Prop where
  inTime : TcpInTime o s g r
  dials : DialsKept s g r

/-- Before the first call. -/
theorem TcpStand.start : TcpStand o s { limit := s.receiveLimit, now := s.started } {} :=
  ⟨.start, .start s⟩

/-- One call keeps it. -/
theorem TcpStand.step (stand : TcpStand o s g r) {told : Program} {more : Records} {step : Step} {tcpNow : Nat}
    (shown : CallShows o s g r more step tcpNow) (tells : Tells o s (r.and more) more g told step) :
    TcpStand o s (told.after o s step (r.and more) more tcpNow) (r.and more) :=
  ⟨stand.inTime.step shown, stand.dials.step tells tcpNow⟩

end StackAccept
