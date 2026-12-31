import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.FullSpec
import TcpLayer.Lemmas.Tier1.HostOpenPassiveNamed
import TcpLayer.Lemmas.Tier1.EndsInUse
import TcpLayer.Lemmas.Tier1.RowsAfterFlush
import TcpLayer.Top.Answers.ResetsOnRecord
import TcpLayer.Top.Answers.RingAfterFlush

/-! # What an OPEN answers, from the row of its place

An OPEN gives a name of its place, or an error with its cause in the row of the place, in the other rows or
in the resets the host still owes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopHandshakeSpecs TcpLayerScoreboard
open fictionet_interface_streams.tcp (TcpBound TcpError TcpHostAnswer TcpName)

set_option autoImplicit false

namespace TcpLayerAnswers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The host has a name left to give to a CLOSED row, and the reports of its last connection are pulled. -/
def CanReopen (s : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) : Prop :=
  s.generation ≠ core.num.U64.MAX ∧ row.reports.pending = false

/-- The answer of a passive OPEN in the place `at_`, with its cause. -/
inductive PassiveSays (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) :
    TcpHostAnswer → Prop
  | unfilled (memory : Tcp.has_memory mem s at_ = ok false) :
      PassiveSays laws s at_ (.Refused .InsufficientResources)
  | listens {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (state : row.state = .Listen) : PassiveSays laws s at_ (.Refused .RemoteSocketUnspecified)
  | connected {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (four : HasFourTuple row.state) : PassiveSays laws s at_ (.Refused .ConnectionAlreadyExists)
  | busy {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (no : ¬ CanReopen s row) : PassiveSays laws s at_ (.Refused .InsufficientResources)
  | stuck {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (owes : row.reset ≠ .None) (full : ((owedLaw laws).view s.owed).length ≤ s.owed_len.val) :
      PassiveSays laws s at_ (.Refused .InsufficientResources)
  | named {row : conn.Conn Bf Rn} {g : U64} (memory : Tcp.has_memory mem s at_ = ok true)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (closed : row.state = .Closed) (can : CanReopen s row)
      (fits : row.reset ≠ .None → s.owed_len.val < ((owedLaw laws).view s.owed).length) :
      PassiveSays laws s at_ (.Named { row := at_, generation := g })

variable {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {answer : TcpHostAnswer}

/-- A row that is not reusable cannot be opened, or the ring has no place for the reset it owes. -/
private theorem busy_or_stuck (laws : TcpStorageLaws mem) {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (kept : Tcp.row_reusable mem s at_ = ok false) :
    ¬ CanReopen s row ∨ row.reset ≠ .None ∧ ((owedLaw laws).view s.owed).length ≤ s.owed_len.val := by
  obtain ⟨_, run, can⟩ := row_reusable_spec laws s at_
  cases Library.ok_inj (kept.symm.trans run)
  by_contra no
  rw [not_or, not_not] at no
  exact nomatch can.mpr
    ⟨row, read, no.1.1, no.1.2, fun owes => Nat.lt_of_not_le fun full => no.2 ⟨owes, full⟩⟩

/-- What a passive OPEN answers (RFC 9293 3.10.1). A refusal changes nothing. -/
theorem open_passive_says (laws : TcpStorageLaws mem) {port : U16} {bound : TcpBound}
    (startLt : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (capOk : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (run : Tcp.host_open_passive mem s at_ port bound = ok (answer, s')) :
    PassiveSays laws s at_ answer ∧ ∀ e, answer = .Refused e → s' = s := by
  obtain ⟨o, _, read, -⟩ := laws.rows.1 s.rows at_
  have effect := TcpLayerHostOpenPassive.host_open_passive_effect mem s at_ port bound
  obtain ⟨filled, memory⟩ : ∃ filled, Tcp.has_memory mem s at_ = ok filled := by
    cases (effect _ _).mp run <;> exact ⟨_, ‹Tcp.has_memory mem s at_ = ok _›⟩
  cases filled with
  | false =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans ((effect _ _).mpr (.unfilled memory)))
    exact ⟨.unfilled memory, fun _ _ => rfl⟩
  | true =>
    obtain ⟨row, rfl⟩ := TcpEffect.Tcp.row_of_has_memory memory read
    have refusal := TcpLayerHostOpenPassive.open_passive_refusal_eq row
    cases state : row.incarnation.state with
    | Closed =>
      rw [state] at refusal
      obtain ⟨can, reuse, iff_⟩ := row_reusable_spec laws s at_
      cases can with
      | false =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans ((effect _ _).mpr (.busy memory read refusal reuse)))
        exact ⟨(busy_or_stuck laws read reuse).elim (.busy read) fun ⟨owes, full⟩ => .stuck read owes full, fun _ _ => rfl⟩
      | true =>
        obtain ⟨row', read', more, quiet, fits⟩ := iff_.mp rfl
        obtain rfl := Option.some.inj (ok_inj (read.symm.trans read'))
        obtain ⟨g, _, given, -⟩ := TcpLayerTier1.host_open_passive_named mem laws.buf laws.runs laws.rows
          laws.owed s at_ port bound row memory read state reuse (fun places view => by
            rw [(owedLaw laws).as_ref] at view
            obtain rfl := ok_inj view
            exact ⟨startLt, capOk⟩)
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans given)
        exact ⟨.named memory read state ⟨more, quiet⟩ fits, nofun⟩
    | Listen =>
      rw [state] at refusal
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj
        (run.symm.trans ((effect _ _).mpr (.refused memory read refusal (TcpEffect.tcp_error_of_eq _))))
      exact ⟨.listens read state, fun _ _ => rfl⟩
    | _ =>
      rw [state] at refusal
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj
        (run.symm.trans ((effect _ _).mpr (.refused memory read refusal (TcpEffect.tcp_error_of_eq _))))
      exact ⟨.connected read (by change HasFourTuple row.incarnation.state; rw [state]; trivial), fun _ _ => rfl⟩

/-- Another row holds a connection of `ends`. -/
def TakenElsewhere (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (ends : conn.Ends) : Prop :=
  ∃ i row, i ≠ at_ ∧ SlotSome mem s i row ∧ HasFourTuple row.state ∧ row.ends = ends

/-- The answer of an active OPEN between `la`, `lp` and `ra`, `rp` in the place `at_`, with its cause. -/
inductive ActiveSays (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (la ra : fictionet_core.addresses.Address) (lp rp : U16) : TcpHostAnswer → Prop
  | localPort (zero : lp = 0#u16) : ActiveSays laws s at_ la ra lp rp (.Refused .ConnectionIllegal)
  | versions (mixed : network_of la ra = ok none) : ActiveSays laws s at_ la ra lp rp (.Refused .InvalidRemote)
  | unfilled (memory : Tcp.has_memory mem s at_ = ok false) :
      ActiveSays laws s at_ la ra lp rp (.Refused .InsufficientResources)
  | taken {net : fictionet_proto_tcp.segment.Network} (one : network_of la ra = ok (some net))
      (elsewhere : TakenElsewhere mem s at_ ⟨net, lp, rp⟩) :
      ActiveSays laws s at_ la ra lp rp (.Refused .ConnectionAlreadyExists)
  | listens {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (state : row.state = .Listen) : ActiveSays laws s at_ la ra lp rp (.Refused .InsufficientResources)
  | refused {net : fictionet_proto_tcp.segment.Network} {row : conn.Conn Bf Rn} {e : user.CallError}
      {told : TcpError} (one : network_of la ra = ok (some net))
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (refusal : TcpEffect.openActiveRefusal row ⟨net, lp, rp⟩ = some e) (error : tcp_error_of e = ok told) :
      ActiveSays laws s at_ la ra lp rp (.Refused told)
  | busy {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (no : ¬ CanReopen s row) : ActiveSays laws s at_ la ra lp rp (.Refused .InsufficientResources)
  | full {net : fictionet_proto_tcp.segment.Network} (one : network_of la ra = ok (some net))
      (no : ¬ ResetsFit laws s at_ ⟨net, lp, rp⟩) : ActiveSays laws s at_ la ra lp rp (.Refused .InsufficientResources)
  | cookie {net : fictionet_proto_tcp.segment.Network} (one : network_of la ra = ok (some net))
      (queued : CookieQueued laws s ⟨net, lp, rp⟩) :
      ActiveSays laws s at_ la ra lp rp (.Refused .ConnectionAlreadyExists)
  | named {net : fictionet_proto_tcp.segment.Network} {row : conn.Conn Bf Rn} {g : U64}
      (memory : Tcp.has_memory mem s at_ = ok true) (port : lp ≠ 0#u16) (one : network_of la ra = ok (some net))
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (closed : row.state = .Closed) (refusal : TcpEffect.openActiveRefusal row ⟨net, lp, rp⟩ = none)
      (can : CanReopen s row) (free : ¬ TakenElsewhere mem s at_ ⟨net, lp, rp⟩)
      (quiet : ¬ CookieQueued laws s ⟨net, lp, rp⟩) (fits : ResetsFit laws s at_ ⟨net, lp, rp⟩) :
      ActiveSays laws s at_ la ra lp rp (.Named { row := at_, generation := g })

/-- The refusal of an active OPEN reads only the state of the row. -/
private theorem refusal_same {B E : Type} {a b : conn.Conn B E} (ends : conn.Ends)
    (same : a.incarnation.state = b.incarnation.state) :
    TcpEffect.openActiveRefusal a ends = TcpEffect.openActiveRefusal b ends := by
  simp only [TcpEffect.openActiveRefusal, same]

/-- What an active OPEN answers (RFC 9293 3.10.1) on a device whose MTU carries a segment. A refusal changes
nothing, and after a name the ring owes no SYN between the two sockets. -/
theorem open_active_says (laws : TcpStorageLaws mem) {now : U64}
    {la ra : fictionet_core.addresses.Address} {lp rp : U16} {mtu : U32} {n : Usize}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (startLt : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (capOk : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (lenLe : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (carries : ∀ net, 0 < (TcpEffect.deviceMss net mtu).val)
    (run : Tcp.host_open_active mem s now at_ (la, lp) (ra, rp) mtu = ok (answer, s')) :
    ActiveSays laws s at_ la ra lp rp answer ∧ (∀ e, answer = .Refused e → s' = s) ∧
      ∀ nm, answer = .Named nm → ∃ net, network_of la ra = ok (some net) ∧ ¬ CookieQueued laws s' ⟨net, lp, rp⟩ := by
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  obtain ⟨o, one⟩ := TcpLayerTopHandshakeOpen.network_of_spec la ra
  rw [one, bind_ok] at run
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.versions one, fun _ _ => rfl, nofun⟩
  | some net =>
  dsimp only at run
  obtain ⟨filled, memory, run⟩ := Library.bind_ok_inv run
  cases filled with
  | false =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.unfilled memory, fun _ _ => rfl, nofun⟩
  | true =>
  obtain ⟨_, _, read, -⟩ := laws.rows.1 s.rows at_
  obtain ⟨row, rfl⟩ := TcpEffect.Tcp.row_of_has_memory memory read
  simp only [↓reduceIte] at run
  obtain ⟨used, taken, usedIff⟩ := TcpLayerTier1.ends_in_use_spec laws count capOk startLt lenLe at_ ⟨net, lp, rp⟩
  rw [taken, bind_ok] at run
  cases used with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨(usedIff.mp rfl).elim (.taken one) (.cookie one), fun _ _ => rfl, nofun⟩
  | false =>
  have free : ¬ TakenElsewhere mem s at_ ⟨net, lp, rp⟩ := fun there => nomatch usedIff.mpr (.inl there)
  have quiet : ¬ CookieQueued laws s ⟨net, lp, rp⟩ := fun there => nomatch usedIff.mpr (.inr there)
  simp only [Bool.false_eq_true, ↓reduceIte, read, bind_ok] at run
  revert run
  cases state : row.incarnation.state with
  | Listen =>
    intro run
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.listens read state, fun _ _ => rfl, nofun⟩
  | Closed =>
    intro run
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    rw [TcpEffect.open_active_refusal_eq, refusal_same (b := row) ⟨net, lp, rp⟩ state.symm, bind_ok] at run
    cases refusal : TcpEffect.openActiveRefusal row ⟨net, lp, rp⟩ with
    | some e =>
      rw [refusal] at run
      obtain ⟨_, error, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨.refused one read refusal error, fun _ _ => rfl, nofun⟩
    | none =>
    rw [refusal] at run
    dsimp only at run
    obtain ⟨can, reuse, canIff⟩ := row_reusable_spec laws s at_
    rw [reuse, bind_ok] at run
    cases can with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨(busy_or_stuck laws read reuse).elim (.busy read) fun ⟨owes, full⟩ => .full one fun fits =>
        Nat.not_le.mpr (fits.own (TcpLayerTopJoin.slotSome_of_read laws ⟨n, count⟩ read) owes) full, fun _ _ => rfl, nofun⟩
    | true =>
    obtain ⟨row', read', more, quiet_, -⟩ := canIff.mp rfl
    obtain rfl := Option.some.inj (ok_inj (read.symm.trans read'))
    have segment : TcpEffect.deviceMss net mtu ≠ 0#u64 := fun zero =>
      absurd (carries net) (by rw [zero]; decide)
    simp only [segment, ↓reduceIte] at run
    by_cases port : lp = 0#u16
    · rw [ite_eq_left port] at run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨.localPort port, fun _ _ => rfl, nofun⟩
    rw [ite_eq_right port] at run
    obtain ⟨resets, counts, run⟩ := Library.bind_ok_inv run
    rw [(owedLaw laws).as_ref, bind_ok] at run
    obtain ⟨room, left, run⟩ := Library.bind_ok_inv run
    have size := Slice.len_val ((owedLaw laws).view s.owed)
    have left := Library.sub_val left
    split at run
    · next more =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      have more : room.val < resets.val := more
      exact ⟨.full one fun fits => by have := fits resets counts; omega, fun _ _ => rfl, nofun⟩
    next fits =>
    have fits : ¬ room.val < resets.val := fits
    obtain ⟨s1, flush, run⟩ := Library.bind_ok_inv run
    obtain ⟨g, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨o, back, read1, slot⟩ := laws.rows.1 s1.rows at_
    rw [slot, bind_ok] at run
    obtain ⟨row1, rfl, closed⟩ : ∃ row1, o = some row1 ∧ row1.incarnation.state = .Closed := by
      rcases (TcpLayerTier1.resetsTaken_of_flush_first laws flush).row at_ with same | ⟨_, before, after⟩
      · exact ⟨row, Library.ok_inj (read1.symm.trans (same.trans read)), state⟩
      · cases Library.ok_inj (before.symm.trans read)
        exact ⟨_, Library.ok_inj (read1.symm.trans after), state⟩
    obtain ⟨_, ⟨opened, -⟩, -⟩ := TcpLayerTopHandshakeOpenMtu.open_active_mtu_full_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws)
      row1 ⟨net, lp, rp⟩ now g mtu (carries net) (by
        rw [TcpEffect.open_active_refusal_eq, refusal_same _ (closed.trans state.symm), refusal])
    simp only [uncurry_apply_pair] at run
    rw [TcpEffect.open_active_on_device_eq, opened, bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine ⟨.named memory port one read state refusal ⟨more, quiet_⟩ free quiet fun other counts' => ?_, nofun, fun _ _ => ⟨net, one,
      fun late => quiet (.of_flush startLt capOk flush late)⟩⟩
    cases Library.ok_inj (counts.symm.trans counts')
    omega
  | _ =>
    intro run
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    rw [TcpEffect.open_active_refusal_eq, refusal_same (b := row) ⟨net, lp, rp⟩ state.symm, bind_ok] at run
    have refusal : TcpEffect.openActiveRefusal row ⟨net, lp, rp⟩ = some .ConnectionAlreadyExists := by
      simp only [TcpEffect.openActiveRefusal, state]
    rw [refusal] at run
    obtain ⟨_, error, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.refused one read refusal error, fun _ _ => rfl, nofun⟩

variable {clock : U64} {la ra : fictionet_core.addresses.Address} {lp rp : U16}

/-- What an OPEN answers does not read the host's clock. -/
theorem PassiveSays.of_clock {laws : TcpStorageLaws mem}
    (said : PassiveSays laws { s with clock := clock } at_ answer) : PassiveSays laws s at_ answer := by
  cases said with
  | unfilled memory => exact .unfilled memory
  | listens read state => exact .listens read state
  | connected read four => exact .connected read four
  | busy read no => exact .busy read no
  | stuck read owes full => exact .stuck read owes full
  | named memory read closed can fits => exact .named memory read closed can fits

theorem ActiveSays.of_clock {laws : TcpStorageLaws mem}
    (said : ActiveSays laws { s with clock := clock } at_ la ra lp rp answer) :
    ActiveSays laws s at_ la ra lp rp answer := by
  cases said with
  | localPort zero => exact .localPort zero
  | versions mixed => exact .versions mixed
  | unfilled memory => exact .unfilled memory
  | taken one elsewhere => exact .taken one elsewhere
  | listens read state => exact .listens read state
  | refused one read refusal error => exact .refused one read refusal error
  | busy read no => exact .busy read no
  | full one no => exact .full one no
  | cookie one queued => exact .cookie one queued
  | named memory port one read closed refusal can free quiet fits =>
    exact .named memory port one read closed refusal can free quiet fits

end TcpLayerAnswers
