import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.User.SeatIss

/-! # The number that `seat_syn_iss` seats

The clock's (RFC 9293 3.4.1), or, where the connection takes the place of one in TIME-WAIT whose last sequence number the
clock's is not past, 2 more than that last number (3.6.1). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {key : Array U8 32#usize} {micros now : U64}

/-- The number of a connection, of which the clock's is `chosen`. -/
def SynNumber (reopen : conn.ReopenState) (chosen number : U32) : Prop :=
  number = chosen ∨ reopen.from_tw = true ∧ ∃ before last top, seq.sub0 reopen.prev_max 1#u64 = ok before ∧
    seq.wire before = ok last ∧ seq.lt32 last chosen = ok false ∧ seq.wire reopen.prev_max = ok top ∧
    number = core.num.U32.wrapping_add top 1#u32

theorem seat_syn_iss_run (run : seat_syn_iss iR iM eR eM row key micros now = ok out) :
    ∃ chosen number seated, isn key row.incarnation.ends (isnTime now micros) = ok chosen ∧
      SynNumber row.reopen chosen number ∧ user.Conn.seat_iss iR iM eR eM row number = ok seated ∧
      out = { seated with incarnation.isn_chosen_at := isnTime now micros } := by
  rw [seat_syn_iss_eq] at run
  obtain ⟨chosen, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨number, raised, run⟩ := Library.bind_ok_inv run
  obtain ⟨seated, seats, run⟩ := Library.bind_ok_inv run
  refine ⟨chosen, number, seated, clock, ?_, seats, (Library.ok_inj run).symm⟩
  split at raised
  · next reopened =>
    obtain ⟨before, sub, raised⟩ := Library.bind_ok_inv raised
    obtain ⟨last, read, raised⟩ := Library.bind_ok_inv raised
    obtain ⟨past, compared, raised⟩ := Library.bind_ok_inv raised
    split at raised
    · exact .inl (Library.ok_inj raised).symm
    · next behind =>
      obtain ⟨top, wire, raised⟩ := Library.bind_ok_inv raised
      exact .inr ⟨reopened, before, last, top, sub, read, Bool.eq_false_iff.mpr behind ▸ compared, wire,
        (Library.ok_inj raised).symm⟩
  · exact .inl (Library.ok_inj raised).symm

/-- What a row that took a SYN in a call at `now` milliseconds and `micros` microseconds has of its connection: it owes the
SYN,ACK, the layer below did not put that off, and its number is chosen at this time. -/
structure TookSyn (key : Array U8 32#usize) (micros now : U64) (row : conn.Conn B E) : Prop where
  state : row.incarnation.state = .SynReceived
  isn : row.incarnation.isn = .Seated
  unsent : row.incarnation.send.max = row.incarnation.send.iss
  first : row.incarnation.retrans.first_handoff = .None
  time : row.incarnation.isn_chosen_at = isnTime now micros
  number : ∃ chosen number, fictionet_layer_tcp.isn key row.incarnation.ends (isnTime now micros) = ok chosen ∧
    SynNumber row.reopen chosen number ∧ seq.CYCLE + core.convert.num.FromU64U32.from number = ok row.incarnation.send.iss

theorem TookSyn.of_seat (run : seat_syn_iss iR iM eR eM row key micros now = ok out) (taken : row.incarnation.state = .SynReceived)
    (first : row.incarnation.retrans.first_handoff = .None) : TookSyn key micros now out := by
  obtain ⟨chosen, number, seated, clock, is, seats, rfl⟩ := seat_syn_iss_run run
  cases (seat_iss_effect ..).mp seats <;> exact ⟨taken, rfl, rfl, first, rfl, chosen, number, clock, is, ‹_›⟩

end TcpEffect
