import Library
import FictionetLayerTcp.Groups.assemble_Runs
import FictionetLayerTcp.Groups.conn_COLD_DEFERRED
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.Assemble.Places
import TcpLayer.Lemmas.Walk

/-! # What a call on a row keeps of it

`RowKept after before`: the row `after` has the send buffer's storage of `before`, and is put off by the layer below
(`Marked`) only if `before` was, between the same ends and with the same type of service octet, which are what its next
hop goes by, and listens only if `before` did. It is plain (`PlainRow`) if `before` was, and its scoreboard has the places
of the one of `before` (`runsPlaces`). Its initial sequence number is that
of `before`, or was chosen in the call, and a dial that has none had none, or was opened in the call. A row that was opened
passively and has a peer has the number of `before`, unless the call may take a SYN (`NumberKept`). Every function of a row
keeps it (`Effect/RowKept/`) but `put_off`, which writes the mark, `reset_settings`, which an OPEN calls on a row that is
not put off, and `set_ecn`, which may offer ECN. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect (runsPlaces)

set_option autoImplicit false

namespace TcpRowKept

variable {B E : Type} {eM : core.convert.AsMut E (Slice assemble.Run)} {a b c : conn.Conn B E}

/-- The layer below put the row off. -/
def Marked (row : conn.Conn B E) : Prop := (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0

/-- A row that is put off was put off before, between the same ends and with the same type of service octet. If it listens,
it listened then. -/
def MarkKept (after before : conn.Conn B E) : Prop :=
  Marked after → Marked before ∧ after.incarnation.ends = before.incarnation.ends ∧
    after.settings.tos = before.settings.tos ∧ (after.incarnation.state = .Listen → before.incarnation.state = .Listen)

/-- A segment with the type of service octet `tos` and the hop limit `hop` has no mark of ECN, and may be forwarded. -/
def PlainSend (tos : U8) (hop : Option U8) : Prop := tos.val % 4 = 0 ∧ hop ≠ some 0#u8

/-- The reset that a row owes, if any, is a plain one. -/
def PlainReset : conn.Reset → Prop
  | .None => True
  | .Owed _ _ tos hop _ _ _ => PlainSend tos hop

theorem PlainReset.none_ : PlainReset .None := trivial

/-- The row does not offer ECN and does not use it, nor do the reset it owes and the octet it keeps for a listener,
and neither names a hop limit of zero. -/
structure PlainRow (row : conn.Conn B E) : Prop where
  offers : row.settings.offer_ecn = .Off
  enabled : row.incarnation.ecn.enabled = .Off
  agreed : row.incarnation.agreed.ecn = .Off
  lives : row.settings.hop_limit ≠ some 0#u8
  listener : row.settings.listener_tos.val % 4 = 0
  reset : PlainReset row.reset

/-- A row is plain if it was. -/
def PlainKept (after before : conn.Conn B E) : Prop := PlainRow before → PlainRow after

/-- What a call may do to initial sequence numbers. -/
structure Seat where
  /-- The numbers that it may choose between two ends, each at a time of the clock in microseconds. -/
  numbers : conn.Ends → U64 → U32 → Prop
  /-- It may open a connection, whose number is still to be chosen. -/
  opens : Prop
  /-- It may seat the connection of a cookie, whose SYN,ACK went out before (RFC 4987 3.6). -/
  cookies : Prop
  /-- It may send a segment. -/
  sends : Prop
  /-- It may take what the peer acknowledges. -/
  acks : Prop := False
  /-- It may take the SYN of a peer, which begins a connection on a row that listens. -/
  takes : Prop := False

instance : Inhabited Seat := ⟨⟨fun _ _ _ => False, False, False, False, False, False⟩⟩

/-- `seat`, where the call may take a SYN. -/
abbrev Seat.taking (seat : Seat) : Seat := { seat with takes := True }

/-- `seat`, where the call may begin a connection. -/
abbrev Seat.opening (seat : Seat) : Seat := { seat.taking with opens := True }

/-- `more` allows what `seat` does. -/
structure Seat.Within (seat more : Seat) : Prop where
  numbers : ∀ ends time number, seat.numbers ends time number → more.numbers ends time number
  opens : seat.opens → more.opens
  cookies : seat.cookies → more.cookies
  sends : seat.sends → more.sends
  acks : seat.acks → more.acks
  takes : seat.takes → more.takes

theorem Seat.Within.refl {seat : Seat} : seat.Within seat := ⟨fun _ _ _ => id, id, id, id, id, id⟩

theorem Seat.Within.taking {seat : Seat} : seat.Within seat.taking :=
  ⟨fun _ _ _ => id, id, id, id, id, fun _ => trivial⟩

/-- The clock's number when the caller shows `now` milliseconds and `micros` microseconds (RFC 9293 3.4.1). -/
def Seat.clock (key : Array U8 32#usize) (micros now : U64) : Seat where
  numbers ends time number := time = TcpEffect.isnTime now micros ∧ isn key ends time = ok number
  opens := False
  cookies := False
  sends := False

/-- The number `iss` between `ends` is one of `seat` at `time`. Or the connection takes the place of one in TIME-WAIT that
sent up to `max`, the number of `seat` is not past that, and `iss` is (RFC 9293 3.6.1). -/
def Seat.Gives (seat : Seat) (ends : conn.Ends) (time iss : U64) : Prop :=
  ∃ chosen number, seat.numbers ends time chosen ∧ seq.CYCLE + core.convert.num.FromU64U32.from number = ok iss ∧
    (number = chosen ∨ ∃ max before last top, seq.sub0 max 1#u64 = ok before ∧ seq.wire before = ok last ∧
      seq.lt32 last chosen = ok false ∧ seq.wire max = ok top ∧ number = core.num.U32.wrapping_add top 1#u32)

/-- The row was opened actively, and its initial number is still to be chosen. -/
def Unnumbered (row : conn.Conn B E) : Prop := row.incarnation.isn = .Due ∧ row.incarnation.opened = .Active

/-- Nothing of the connection was sent, its SYN neither. -/
def SentNothing (row : conn.Conn B E) : Prop := row.incarnation.send.max.val ≤ row.incarnation.send.iss.val

/-- The row was opened passively if it listens. -/
def PassiveListen (row : conn.Conn B E) : Prop := row.incarnation.state = .Listen → row.incarnation.opened = .Passive

/-- The connection of the row is being opened. -/
def Opening (row : conn.Conn B E) : Prop := row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived

/-- The first segment of the row was sent, or the layer below put it off, and its retries count from `since`. -/
def RetriesSince (row : conn.Conn B E) (since : U64) : Prop :=
  (row.incarnation.retrans.first_handoff = .Deferred ∨ row.incarnation.send.una.val < row.incarnation.send.max.val) ∧
    row.incarnation.retrans.retry_since = since

/-- The peer has acknowledged our SYN, or more than it had. -/
def Acked (after before : conn.Conn B E) : Prop :=
  before.incarnation.send.una.val < after.incarnation.send.una.val ∨
    after.incarnation.send.iss.val < after.incarnation.send.una.val

/-- What lasts of a row that keeps its number: what was sent is still sent, and its connection is being opened only if it
was. Then, unless the call may send, its first segment counts its retries from where it did, until the peer acknowledges
something. -/
structure Lasts (seat : Seat) (after before : conn.Conn B E) : Prop where
  sent : before.incarnation.send.max.val ≤ after.incarnation.send.max.val
  opening : Opening after → Opening before
  waits : seat.sends ∨ seat.acks ∨ (Opening after → Acked after before ∨
    after.incarnation.send.una = before.incarnation.send.una ∧ ∀ since, RetriesSince before since → RetriesSince after since)

/-- What `NumberKept` reads. -/
def numberReads (row : conn.Conn B E) : conn.Isn × U64 × U64 × conn.Ends × conn.Opened :=
  (row.incarnation.isn, row.incarnation.send.iss, row.incarnation.isn_chosen_at, row.incarnation.ends,
    row.incarnation.opened)

/-- A row that was opened passively dials nobody, and has its number once it has a peer. -/
def Settled (row : conn.Conn B E) : Prop :=
  row.incarnation.opened = .Passive →
    row.incarnation.state ≠ .SynSent ∧ (row.incarnation.state = .SynReceived → row.incarnation.isn = .Seated)

/-- A listener's connection that is being opened was so before, with the number that it had, and `Lasts` says the rest. -/
def Stays (seat : Seat) (after before : conn.Conn B E) : Prop :=
  after.incarnation.opened = .Passive → Opening after → numberReads after = numberReads before ∧ Lasts seat after before

theorem Settled.of_rest (rest : a.incarnation.opened = .Passive → ¬ Opening a) : Settled a :=
  fun passive => ⟨rest passive ∘ .inl, fun taken => (rest passive (.inr taken)).elim⟩

theorem Settled.of_reads (settled : Settled b) (reads : numberReads a = numberReads b)
    (dials : a.incarnation.state = .SynSent → b.incarnation.state = .SynSent) (opening : Opening a → Opening b) : Settled a :=
  fun passive =>
    have ⟨peerless, seated⟩ := settled ((congrArg (·.2.2.2.2) reads).symm.trans passive)
    ⟨peerless ∘ dials, fun taken =>
      (congrArg (·.1) reads).trans (seated ((opening (.inr taken)).resolve_left peerless))⟩

/-- What is kept of the initial number of a row. -/
structure NumberKept (seat : Seat) (after before : conn.Conn B E) : Prop where
  /-- That of a row that has a peer is chosen at `seat`, or a cookie's, which only a listener takes, or the one it had
  between the same ends, and what `Lasts` says of it. -/
  seated : after.incarnation.isn = .Seated → after.incarnation.ends.remote_port = 0#u16 ∨
    seat.Gives after.incarnation.ends after.incarnation.isn_chosen_at after.incarnation.send.iss ∨
    seat.cookies ∧ (PassiveListen before → after.incarnation.opened = .Passive) ∨
    before.incarnation.isn = .Seated ∧ after.incarnation.send.iss = before.incarnation.send.iss ∧
      after.incarnation.isn_chosen_at = before.incarnation.isn_chosen_at ∧
      after.incarnation.ends = before.incarnation.ends ∧ after.incarnation.opened = before.incarnation.opened ∧
      Lasts seat after before
  /-- Only a dial that had no number has none, or one that is opened now. It is in SYN-SENT only if it was, and only a call
  that sends makes it send. -/
  dial : PassiveListen before → Unnumbered after → seat.opens ∨ Unnumbered before ∧
    (after.incarnation.state = .SynSent → before.incarnation.state = .SynSent) ∧
    (seat.sends ∨ (SentNothing before → SentNothing after))
  listens : PassiveListen before → PassiveListen after
  /-- Only a call that takes a SYN leaves a connection of a listener without a number, or gives it one. -/
  settled : seat.takes ∨ (Settled before → Settled after ∧ Stays seat after before)

structure RowKept (eM : core.convert.AsMut E (Slice assemble.Run)) (seat : Seat) (after before : conn.Conn B E) : Prop where
  storage : after.send_buffer.storage = before.send_buffer.storage
  mark : MarkKept after before
  plain : PlainKept after before
  runs : runsPlaces eM after.sacked.rows = runsPlaces eM before.sacked.rows
  number : NumberKept seat after before

/-- A state is this one only where the one it was read from is, by the `match` that answered it. -/
macro "state_by " read:ident : tactic => `(tactic|
  (intro is; subst is; split at $read:ident <;> first | assumption | cases Library.ok_inj $read))

theorem MarkKept.trans (h : MarkKept a b) (k : MarkKept b c) : MarkKept a c := fun marked =>
  have ⟨mark, ends, tos, listens⟩ := h marked
  have ⟨mark', ends', tos', listens'⟩ := k mark
  ⟨mark', ends.trans ends', tos.trans tos', listens' ∘ listens⟩

theorem MarkKept.same (mask : a.incarnation.cold_mask = b.incarnation.cold_mask)
    (ends : a.incarnation.ends = b.incarnation.ends) (tos : a.settings.tos = b.settings.tos := by rfl)
    (listens : a.incarnation.state = .Listen → b.incarnation.state = .Listen := by first | exact id | (intro h; cases h)) :
    MarkKept a b :=
  fun marked => ⟨by unfold Marked at *; rwa [mask] at marked, ends, tos, listens⟩

/-- What `PlainRow` reads. -/
def plainReads (row : conn.Conn B E) : conn.Ecn × conn.Ecn × conn.Ecn × Option U8 × U8 × conn.Reset :=
  (row.settings.offer_ecn, row.incarnation.ecn.enabled, row.incarnation.agreed.ecn, row.settings.hop_limit,
    row.settings.listener_tos, row.reset)

theorem PlainKept.trans (h : PlainKept a b) (k : PlainKept b c) : PlainKept a c := h ∘ k

theorem PlainKept.same (reads : plainReads a = plainReads b) : PlainKept a b := fun plain => by
  simp only [plainReads, Prod.mk.injEq] at reads
  obtain ⟨offers, enabled, agreed, hop, listener, reset⟩ := reads
  exact ⟨offers ▸ plain.offers, enabled ▸ plain.enabled, agreed ▸ plain.agreed, hop ▸ plain.lives,
    listener ▸ plain.listener, reset ▸ plain.reset⟩

variable {seat : Seat}

theorem Lasts.trans (h : Lasts seat a b) (k : Lasts seat b c) (iss : a.incarnation.send.iss = b.incarnation.send.iss) :
    Lasts seat a c where
  sent := k.sent.trans h.sent
  opening := k.opening ∘ h.opening
  waits := by
    rcases h.waits with sends | acks | h'
    · exact .inl sends
    · exact .inr (.inl acks)
    refine k.waits.imp_right (.imp_right fun k' opens => ?_)
    have := k' (h.opening opens)
    unfold Acked at *
    rw [iss] at h' ⊢
    rcases h' opens with acked | ⟨same, put⟩
    · refine .inl ?_
      rcases this with _ | ⟨same, -⟩
      · omega
      · rwa [← same]
    · rw [same]
      exact this.imp_right fun ⟨same', put'⟩ => ⟨same', fun since was => put since (put' since was)⟩

theorem Lasts.mono {seat' : Seat} (h : Lasts seat a b) (more : seat.Within seat') : Lasts seat' a b :=
  { h with waits := h.waits.imp more.sends (.imp_left more.acks) }

theorem Stays.trans (h : Stays seat a b) (k : Stays seat b c) : Stays seat a c := fun passive opens =>
  have ⟨reads, late⟩ := h passive opens
  have ⟨reads', early⟩ := k ((congrArg (·.2.2.2.2) reads).symm.trans passive) (late.opening opens)
  ⟨reads.trans reads', late.trans early (congrArg (·.2.1) reads)⟩

theorem Stays.of_rest (rest : a.incarnation.opened = .Passive → ¬ Opening a) : Stays seat a b :=
  fun passive opens => (rest passive opens).elim

theorem Stays.mono {seat' : Seat} (h : Stays seat a b) (more : seat.Within seat') : Stays seat' a b :=
  fun passive opens => (h passive opens).imp_right (.mono · more)

/-- A call that sends nothing and takes no acknowledgement. -/
theorem Stays.still {seat' : Seat} (h : Stays seat a b) (sends : ¬ seat.sends) (acks : ¬ seat.acks) : Stays seat' a b :=
  fun passive opens => (h passive opens).imp_right fun lasts =>
    { lasts with waits := .inr (.inr ((lasts.waits.resolve_left sends).resolve_left acks)) }

/-- What `Lasts` reads of the retries. -/
def retryReads (row : conn.Conn B E) : U64 × conn.FirstHandoff × U64 :=
  (row.incarnation.send.una, row.incarnation.retrans.first_handoff, row.incarnation.retrans.retry_since)

/-- A row that is past the opening of its connection. -/
theorem Lasts.past (past : ¬ Opening a) (sent : b.incarnation.send.max.val ≤ a.incarnation.send.max.val) : Lasts seat a b :=
  ⟨sent, fun opens => (past opens).elim, .inr (.inr fun opens => (past opens).elim)⟩

theorem Lasts.same (reads : retryReads a = retryReads b := by rfl) (opening : Opening a → Opening b := by exact id)
    (sent : b.incarnation.send.max.val ≤ a.incarnation.send.max.val := by exact le_rfl) : Lasts seat a b := by
  simp only [retryReads, Prod.mk.injEq] at reads
  obtain ⟨una, handoff, retry⟩ := reads
  exact ⟨sent, opening, .inr (.inr fun _ => .inr ⟨una, fun _ ⟨waits, since⟩ =>
    ⟨waits.imp handoff.trans fun out => una ▸ out.trans_le sent, retry.trans since⟩⟩)⟩

theorem Stays.refl : Stays seat a a := fun _ _ => ⟨rfl, .same⟩

theorem NumberKept.trans (h : NumberKept seat a b) (k : NumberKept seat b c) : NumberKept seat a c where
  seated is := by
    obtain peerless | chosen | cookie | ⟨was, iss, time, ends, opened, lasts⟩ := h.seated is
    · exact .inl peerless
    · exact .inr (.inl chosen)
    · exact .inr (.inr (.inl ⟨cookie.1, cookie.2 ∘ k.listens⟩))
    · rw [iss, time, ends, opened]
      exact (k.seated was).imp_right (.imp_right (.imp_right fun ⟨was, iss', time, ends, opened, before⟩ =>
        ⟨was, iss', time, ends, opened, lasts.trans before iss⟩))
  dial passive due := by
    rcases h.dial (k.listens passive) due with opens | ⟨mid, dials, sent⟩
    · exact .inl opens
    · refine (k.dial passive mid).imp_right fun ⟨was, dialled, before⟩ => ⟨was, dialled ∘ dials, ?_⟩
      exact sent.elim .inl fun sent => before.imp_right (sent ∘ ·)
  listens := h.listens ∘ k.listens
  settled := h.settled.elim .inl fun late => k.settled.imp_right fun early was =>
    have ⟨mid, first⟩ := early was
    (late mid).imp_right (·.trans first)

theorem NumberKept.mono {seat' : Seat} (h : NumberKept seat a b) (more : seat.Within seat') : NumberKept seat' a b where
  seated is := (h.seated is).imp_right (.imp
    (fun ⟨chosen, number, of_, rest⟩ => ⟨chosen, number, more.numbers _ _ _ of_, rest⟩) (.imp (.imp_left more.cookies)
      fun ⟨was, iss, time, ends, opened, lasts⟩ => ⟨was, iss, time, ends, opened, lasts.mono more⟩))
  dial passive due := (h.dial passive due).imp more.opens fun ⟨was, dials, sent⟩ => ⟨was, dials, sent.imp_left more.sends⟩
  listens := h.listens
  settled := h.settled.imp more.takes fun kept was => (kept was).imp_right (.mono · more)

theorem NumberKept.of_reads (reads : numberReads a = numberReads b)
    (dials : a.incarnation.state = .SynSent → b.incarnation.state = .SynSent) (listens : PassiveListen b → PassiveListen a)
    (opening : Opening a → Opening b)
    (sent : a.incarnation.isn = .Due → seat.sends ∨ a.incarnation.send.max.val ≤ b.incarnation.send.max.val)
    (lasts : a.incarnation.isn = .Seated → Lasts seat a b) : NumberKept seat a b := by
  have settled (was : Settled b) : Settled a ∧ Stays seat a b :=
    have is := was.of_reads reads dials opening
    ⟨is, fun passive opens => ⟨reads, lasts ((is passive).2 (opens.resolve_left (is passive).1))⟩⟩
  simp only [numberReads, Prod.mk.injEq] at reads
  exact ⟨fun seated => .inr (.inr (.inr ⟨reads.1 ▸ seated, reads.2.1, reads.2.2.1, reads.2.2.2.1,
    reads.2.2.2.2, lasts seated⟩)), fun _ due =>
    .inr ⟨⟨reads.1 ▸ due.1, reads.2.2.2.2 ▸ due.2⟩, dials, (sent due.1).imp_right fun less nothing =>
      less.trans (nothing.trans_eq (congrArg UScalar.val reads.2.1.symm))⟩, listens, .inr settled⟩

/-- What was sent is sent, and the connection is opened as far as it was, or past that. -/
macro "lasts_by" : tactic => `(tactic|
  exact fun _ => by first | exact .same | exact .past (by rintro (h | h) <;> cases h) le_rfl)

theorem NumberKept.same (reads : numberReads a = numberReads b)
    (dials : a.incarnation.state = .SynSent → b.incarnation.state = .SynSent := by first | exact id | (intro h; cases h))
    (listens : a.incarnation.state = .Listen → b.incarnation.state = .Listen := by first | exact id | (intro h; cases h))
    (opening : Opening a → Opening b := by first | exact id | (rintro (h | h) <;> cases h))
    (sent : a.incarnation.isn = .Due → seat.sends ∨ a.incarnation.send.max.val ≤ b.incarnation.send.max.val :=
      by exact fun _ => .inr le_rfl)
    (lasts : a.incarnation.isn = .Seated → Lasts seat a b := by lasts_by) :
    NumberKept seat a b :=
  .of_reads reads dials (fun passive now => (congrArg (·.2.2.2.2) reads).trans (passive (listens now))) opening sent lasts

/-- What is kept of `c` in `b` is kept in a row written from `b` with its number and ends. -/
theorem NumberKept.written (h : NumberKept seat b c) (reads : numberReads a = numberReads b := by rfl)
    (dials : a.incarnation.state = .SynSent → b.incarnation.state = .SynSent := by first | exact id | (intro h; cases h))
    (listens : a.incarnation.state = .Listen → b.incarnation.state = .Listen := by first | exact id | (intro h; cases h))
    (opening : Opening a → Opening b := by first | exact id | (rintro (h | h) <;> cases h))
    (sent : a.incarnation.isn = .Due → seat.sends ∨ a.incarnation.send.max.val ≤ b.incarnation.send.max.val :=
      by exact fun _ => .inr le_rfl)
    (lasts : a.incarnation.isn = .Seated → Lasts seat a b := by lasts_by) :
    NumberKept seat a c := (NumberKept.same reads dials listens opening sent lasts).trans h

/-- The number is still to be chosen. -/
theorem NumberKept.due (due : a.incarnation.isn = .Due) (rest : seat.takes ∨ (a.incarnation.opened = .Passive → ¬ Opening a))
    (dial : PassiveListen b → a.incarnation.opened = .Active → seat.opens)
    (listens : PassiveListen b → PassiveListen a := by exact fun _ now => nomatch now) : NumberKept seat a b :=
  ⟨fun seated => (nomatch due.symm.trans seated), fun passive now => .inl (dial passive now.2), listens,
    rest.imp_right fun rest _ => ⟨.of_rest rest, .of_rest rest⟩⟩

/-- The row has no peer, and it is no dial that waits for a number. -/
theorem NumberKept.peerless (port : a.incarnation.ends.remote_port = 0#u16) (past : ¬ Opening a) (numbered : ¬ Unnumbered a)
    (passive : PassiveListen a) : NumberKept seat a b :=
  ⟨fun _ => .inl port, fun _ due => (numbered due).elim, fun _ => passive, .inr fun _ => ⟨.of_rest fun _ => past, .of_rest fun _ => past⟩⟩

theorem RowKept.trans (h : RowKept eM seat a b) (k : RowKept eM seat b c) : RowKept eM seat a c :=
  ⟨h.storage.trans k.storage, h.mark.trans k.mark, h.plain.trans k.plain, h.runs.trans k.runs, h.number.trans k.number⟩

theorem RowKept.mono {seat' : Seat} (h : RowKept eM seat a b) (more : seat.Within seat') :
    RowKept eM seat' a b := { h with number := h.number.mono more }

/-- What a call that takes an acknowledgement keeps. -/
theorem RowKept.of_acks (h : RowKept eM { seat with acks := True } a b) (acked : Opening b → Acked a b) : RowKept eM seat a b :=
  have waited (lasts : Lasts { seat with acks := True } a b) : Lasts seat a b :=
    { lasts with waits := lasts.waits.imp_right fun _ => .inr fun opens => .inl (acked (lasts.opening opens)) }
  { h with number := { h.number with
      seated := fun is => (h.number.seated is).imp_right (.imp_right (.imp_right fun ⟨was, iss, time, ends, opened, lasts⟩ =>
        ⟨was, iss, time, ends, opened, waited lasts⟩))
      settled := h.number.settled.imp_right fun kept was =>
        (kept was).imp_right fun stays passive opens => (stays passive opens).imp_right waited } }

/-- A row whose number, whatever it is, is that of a cookie, which only a listener takes. -/
theorem RowKept.of_cookie (h : RowKept eM { seat with numbers := fun _ _ _ => True } a b) (cookies : seat.cookies)
    (passive : PassiveListen b → a.incarnation.opened = .Passive) : RowKept eM seat a b :=
  { h with number := ⟨fun _ => .inr (.inr (.inl ⟨cookies, passive⟩)), h.number.dial, h.number.listens,
    h.number.settled.imp_right fun kept was =>
      (kept was).imp_right fun stays passive opens => (stays passive opens).imp_right fun lasts => { lasts with }⟩ }

theorem RowKept.same (storage : a.send_buffer.storage = b.send_buffer.storage)
    (mask : a.incarnation.cold_mask = b.incarnation.cold_mask) (ends : a.incarnation.ends = b.incarnation.ends)
    (tos : a.settings.tos = b.settings.tos := by rfl) (reads : plainReads a = plainReads b := by rfl)
    (listens : a.incarnation.state = .Listen → b.incarnation.state = .Listen := by first | exact id | (intro h; cases h))
    (number : numberReads a = numberReads b := by rfl)
    (dials : a.incarnation.state = .SynSent → b.incarnation.state = .SynSent := by first | exact id | (intro h; cases h))
    (opening : Opening a → Opening b := by first | exact id | (rintro (h | h) <;> cases h))
    (sent : a.incarnation.isn = .Due → seat.sends ∨ a.incarnation.send.max.val ≤ b.incarnation.send.max.val :=
      by exact fun _ => .inr le_rfl)
    (lasts : a.incarnation.isn = .Seated → Lasts seat a b := by lasts_by)
    (runs : a.sacked.rows = b.sacked.rows := by rfl) :
    RowKept eM seat a b :=
  ⟨storage, .same mask ends tos listens, .same reads, congrArg _ runs, .same number dials listens opening sent lasts⟩

/-- A row written from one that kept it, with the storage, the mark and the ends as they were. -/
theorem RowKept.written (h : RowKept eM seat b c) (storage : a.send_buffer.storage = b.send_buffer.storage)
    (mask : a.incarnation.cold_mask = b.incarnation.cold_mask) (ends : a.incarnation.ends = b.incarnation.ends)
    (tos : a.settings.tos = b.settings.tos := by rfl) (reads : plainReads a = plainReads b := by rfl)
    (listens : a.incarnation.state = .Listen → b.incarnation.state = .Listen := by first | exact id | (intro h; cases h))
    (number : numberReads a = numberReads b := by rfl)
    (dials : a.incarnation.state = .SynSent → b.incarnation.state = .SynSent := by first | exact id | (intro h; cases h))
    (opening : Opening a → Opening b := by first | exact id | (rintro (h | h) <;> cases h))
    (sent : a.incarnation.isn = .Due → seat.sends ∨ a.incarnation.send.max.val ≤ b.incarnation.send.max.val :=
      by exact fun _ => .inr le_rfl)
    (lasts : a.incarnation.isn = .Seated → Lasts seat a b := by lasts_by)
    (runs : a.sacked.rows = b.sacked.rows := by rfl) :
    RowKept eM seat a c :=
  (RowKept.same storage mask ends tos reads listens number dials opening sent lasts runs).trans h

/-- A row kept from one written with the storage, the mark and the ends of `c`. -/
theorem RowKept.from_written (h : RowKept eM seat a b) (storage : b.send_buffer.storage = c.send_buffer.storage)
    (mask : b.incarnation.cold_mask = c.incarnation.cold_mask) (ends : b.incarnation.ends = c.incarnation.ends)
    (tos : b.settings.tos = c.settings.tos := by rfl) (reads : plainReads b = plainReads c := by rfl)
    (listens : b.incarnation.state = .Listen → c.incarnation.state = .Listen := by first | exact id | (intro h; cases h))
    (number : numberReads b = numberReads c := by rfl)
    (dials : b.incarnation.state = .SynSent → c.incarnation.state = .SynSent := by first | exact id | (intro h; cases h))
    (opening : Opening b → Opening c := by first | exact id | (rintro (h | h) <;> cases h))
    (sent : b.incarnation.isn = .Due → seat.sends ∨ b.incarnation.send.max.val ≤ c.incarnation.send.max.val :=
      by exact fun _ => .inr le_rfl)
    (lasts : b.incarnation.isn = .Seated → Lasts seat b c := by lasts_by)
    (runs : b.sacked.rows = c.sacked.rows := by rfl) :
    RowKept eM seat a c := h.trans (.same storage mask ends tos reads listens number dials opening sent lasts runs)

/-- The mark is bit 2 of `cold_mask`. -/
theorem marked_iff : Marked a ↔ a.incarnation.cold_mask.bv.getLsbD 2 = true := by
  unfold Marked
  rw [show conn.COLD_DEFERRED.val = 2 ^ 2 by simp [conn.COLD_DEFERRED], Nat.and_two_pow, BitVec.getLsbD]
  show _ ↔ Nat.testBit a.incarnation.cold_mask.val 2 = true
  cases Nat.testBit a.incarnation.cold_mask.val 2 <;> simp

theorem MarkKept.bits
    (mask : a.incarnation.cold_mask.bv.getLsbD 2 = true → b.incarnation.cold_mask.bv.getLsbD 2 = true)
    (ends : a.incarnation.ends = b.incarnation.ends) (tos : a.settings.tos = b.settings.tos)
    (listens : a.incarnation.state = .Listen → b.incarnation.state = .Listen := by first | exact id | (intro h; cases h)) :
    MarkKept a b :=
  fun marked => ⟨marked_iff.mpr (mask (marked_iff.mp marked)), ends, tos, listens⟩

/-- A row whose mark was cleared. -/
theorem MarkKept.cleared (mask : a.incarnation.cold_mask.bv.getLsbD 2 = true → False) : MarkKept a b :=
  fun marked => (mask (marked_iff.mp marked)).elim

end TcpRowKept
