import UdpLayer.Effect.Prepare
import UdpLayer.Lemmas.Sim.NextSend

/-! # Prepare keeps `Sim`

`prepare_sim`: `Layer.prepare` holds back while an IP SEND error waits for
`pull`, while every queued datagram waits, or while the one whose turn it is
cannot go (`pull` refuses it up). Else it offers that datagram. It is no
`rfc/udp` event. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `Layer.prepare` from `s` at `now` returns, `o` and `s1`, does for run
`q`: `Sim` kept, datagrams deferred at another time retried, and either nothing
prepared, with nothing to pull when every queued datagram waits, or a prepared
datagram, at most 65535 octets and `Ready`. -/
structure PrepareOut (s : Udp X M P R AD) (now : U64) (c : Cfg) (q : Udp.Host.Run)
    (ups : List Up') (n : Usize) (o : Option (fictionet_core.layer.Header Rd))
    (s1 : Udp X M P R AD) : Prop where
  /-- What `prepare` returns. -/
  prepare : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    mem s now = ok (o, s1)
  /-- `Sim` after it, with no event. -/
  sim : Sim mem c s1 q ups n
  /-- Nothing prepared or pulled: no error waits, and every queued datagram does. -/
  idle : o = none → ∀ s'',
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s1 now = ok (.Nothing, s'') →
    s1.send_error = none ∧ q.errors = [] ∧ AllWait mem s1.rows n
  /-- A prepared datagram is at most 65535 octets and `Ready`. -/
  ready : ∀ hd, o = some hd → hd.len.val ≤ 65535 ∧ Ready mem s1 n hd
  /-- The rows and `deferred_at` as they were, or cleared when `now` moved on. -/
  kept : ∃ mid, Retried mem s n now mid ∧ s1 = { mid with chosen := s1.chosen }
  /-- The waiting send error is the same. -/
  send_error : s1.send_error = s.send_error
  /-- With no error waiting, `deferred_at` is cleared or `now`. -/
  deferred_at : s.send_error = none →
    s1.deferred_at = core.num.U64.MAX ∨ s1.deferred_at = now

/-- `Layer.prepare` returns, and does what `PrepareOut` says. -/
theorem prepare_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n) (now : U64) :
    ∃ o s1, PrepareOut mem s now c q ups n o s1 := by
  by_cases free : s.send_error = none
  swap
  · exact ⟨none, _, {
      prepare := prepare_of_prepares mem (.owed free), sim := sim_chosen hs _
      idle := fun _ _ pull => by
        have := pull_nothing_free mem pull
        exact (free this).elim
      ready := fun _ h => nomatch h
      kept := ⟨s, .kept, rfl⟩, send_error := rfl, deferred_at := fun h => (free h).elim }⟩
  obtain ⟨turn, s1, next, retried, current, found⟩ := next_turn hRows hs now
  have sim := retried.sim hRows hs
  have error : s1.send_error = s.send_error := by cases retried <;> rfl
  have free1 := error.trans free
  have errors : q.errors = [] := by rw [hs.errs, free]
  -- What `prepare` leaves, whatever it chose, but for its answer.
  have out {o : Prepared} {chosen : Usize} (run : Prepares mem s now o { s1 with chosen })
      (idle : o = none → ∀ s'', _ → AllWait mem s1.rows n)
      (ready : ∀ hd, o = some hd → hd.len.val ≤ 65535 ∧ Ready mem { s1 with chosen } n hd) :
      PrepareOut mem s now c q ups n o { s1 with chosen } := {
    prepare := prepare_of_prepares mem run, sim := sim_chosen sim _
    idle := fun nothing s'' pull => ⟨free1, errors, idle nothing s'' pull⟩, ready
    kept := ⟨s1, retried, rfl⟩, send_error := error, deferred_at := fun _ => current }
  cases turn with
  | none => exact ⟨none, _, out (.idle free next) (fun _ _ _ => found) fun _ h => nomatch h⟩
  | some at_ =>
    obtain ⟨g, view⟩ := sim.rows
    obtain ⟨sock, es, met, pay, m, taken, sends⟩ := next_send found view
    -- `pull` would find the same datagram, and judge it the same.
    let s2 : Udp X M P R AD := { s1 with chosen := core.num.Usize.MAX }
    have sends2 : NextSend mem c s2.rows n g at_ sock es met pay m taken := sends
    have sim2 : Sim mem c s2 q ups n := sim_chosen sim _
    obtain ⟨can, goes2, yes, no⟩ := sends2.can_go hRows sim2
    have goes : CanGo mem s1 m can := by
      cases goes2 with
      | acquiring source asked => exact .acquiring source asked
      | sourced source asked => exact .sourced source asked
    cases can with
    | false =>
      refine ⟨none, _, out (.unfit free next sends.first goes) (fun _ s'' pull => ?_) fun _ h => nomatch h⟩
      obtain ⟨notLocal, verdict, _⟩ := no rfl
      obtain ⟨_, _, _, refused, _⟩ := sends2.refused hM hP hRows sim2 view verdict
      have dropped := pull_of_pulls mem (s := s2) (.judged free1 ⟨retry_at_current current, next.next⟩ sends2.first goes2
        (unsendable_to_run mem refused))
      cases Library.ok_inj (dropped.symm.trans pull)
    | true =>
      obtain ⟨fits, initializing, source, unspecified⟩ := yes rfl
      have small : m.len.val + 8 ≤ Udp.maxLength := by
        obtain ⟨_, judged, bound⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
        exact bound (Library.ok_inj (judged.symm.trans fits))
      have header := UdpLayerSend.header_val
      simp only [Udp.maxLength] at small
      obtain ⟨len, total, value⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by scalar_tac))
      obtain ⟨requested, asked⟩ := UdpEffect.send_of_returns m.local m.remote m.entry len initializing
      have from_ : (if initializing then ok m.local else resolved m.local s1.source4 s1.source6) = ok m.local := by
        rcases source with ⟨rfl, _, own⟩ | ⟨rfl, _⟩
        · exact own
        · rfl
      refine ⟨_, _, out (.ready free next sends.first goes unspecified from_ total asked) (fun h => nomatch h) ?_⟩
      rintro _ ⟨⟩
      exact ⟨by show len.val ≤ _; omega, free1, at_, sock, es, met, pay, m, m.local, initializing, rfl, sends.within,
        sends.read, sends.queue.view, sends.place, fits, total, asked, rfl, source⟩

end UdpLayerSim
