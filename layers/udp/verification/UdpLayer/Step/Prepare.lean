import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.Ready
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Lemmas.Memory
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Record.Build.Header
import UdpLayer.Effect.Unsendable
import UdpLayer.Effect.First
import UdpLayer.Record.Build.IpSend

/-! # Prepare keeps `Sim`

`prepare_sim`: `Layer.prepare` holds back while an IP SEND error waits to be
pulled, when every queued send is deferred at `now`, or while the next
non-deferred queued send no longer fits the effective `MMS_S` (leaving it for
`pull` to refuse up); otherwise it selects the next non-deferred queued send.
It logs no `rfc/udp` event and keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `Layer.prepare` from `s` at `now` returns, `o` and `s1`, does for run
`q`: `Sim` kept, deferrals cleared at a new `now`, and either nothing
prepared, with nothing to pull, every send queue empty or deferred at `now`,
or a prepared datagram, at most 65535 octets and `Ready`. -/
structure PrepareOut (s : Udp X M P R AD) (now : U64) (c : Cfg) (q : Udp.Host.Run)
    (ups : List Up') (n : Usize) (o : Option (fictionet_core.layer.Header Rd))
    (s1 : Udp X M P R AD) : Prop where
  /-- What `prepare` returns. -/
  prepare : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    mem s now = ok (o, s1)
  /-- `Sim` after it, with no event. -/
  sim : Sim mem c s1 q ups n
  /-- With no error waiting, a deferral at another time is cleared. -/
  clears_deferral : s.send_error = none → s.deferred_at ≠ core.num.U64.MAX → now ≠ s.deferred_at →
    s1.deferred_at = core.num.U64.MAX
  /-- Nothing prepared or pulled: no error waits; each send queue is empty or deferred at `now`. -/
  idle : o = none → ∀ s'',
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s1 now = ok (.Nothing, s'') →
    s1.send_error = none ∧ q.errors = [] ∧
    (∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows i = ok (some sock) →
      sock.tx.len = 0#usize ∨
        (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true))
  /-- A prepared datagram is at most 65535 octets and `Ready`. -/
  ready : ∀ hd, o = some hd → hd.len.val ≤ 65535 ∧ Ready mem s1 n hd
  /-- The rows and `deferred_at` as they were, or cleared when `now` moved on. -/
  kept : SelectKept mem s s1 n now
  /-- The waiting send error is the same. -/
  send_error : s1.send_error = s.send_error
  /-- With no error waiting, `deferred_at` is cleared or `now`. -/
  deferred_at : s.send_error = none →
    s1.deferred_at = core.num.U64.MAX ∨ s1.deferred_at = now
  /-- The row of a prepared datagram is not deferred, unless no deferral is set. -/
  fresh : ∀ hd, o = some hd → ∀ sock,
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows s1.chosen = ok (some sock) →
    sock.deferred = true → s1.deferred_at = core.num.U64.MAX

/-- `Layer.prepare` holds back while an IP SEND error is waiting to be pulled,
when all remaining queued sends are deferred at `now`, or while the next
non-deferred queued send no longer fits the effective `MMS_S` (leaving it for
`pull` to refuse up); otherwise it selects the next non-deferred queued send.
It emits no RFC event, preserves `Sim`, guarantees `q.errors = []` and that
every non-empty send queue is deferred at `now` when both `prepare = none` and
`pull = Nothing` at `now`, clears deferrals when `now ≠ deferred_at`, and leaves
`Ready` with `hd.len ≤ 65535` when returning `some hd`. -/
theorem prepare_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n) (now : U64) :
    ∃ o s1, PrepareOut mem s now c q ups n o s1 := by
  cases hse : s.send_error with
  | some f =>
    refine ⟨none, { s with chosen := core.num.Usize.MAX },
        { prepare := ?_,
          sim := (by
                   refine sim_frame hs [.chosen] [] (by sim_same) (by sim_kept) ?_
                   sim_rest),
          clears_deferral := (fun h => by rw [hse] at h; cases h),
          idle := (fun _ s'' hpull => by
            have hU : s.send_error_at ≠ UNFIT := by
              rcases hs.config.send_error with h | h
              · rw [hse] at h; cases h
              · exact h
            simp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
              Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
              hse, hU] at hpull
            obtain ⟨_, _, report⟩ := Library.bind_ok_inv hpull
            cases (congrArg Prod.fst (Library.ok_inj report))),
          ready := (fun _ h => by cases h),
          kept := Or.inl ⟨rfl, rfl⟩,
          send_error := rfl,
          deferred_at := (fun h => by rw [hse] at h; cases h),
          fresh := fun _ h => by cases h }⟩
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    simp [hse]
  | none =>
    have herrs : q.errors = [] := by rw [hs.errs, hse]
    obtain ⟨s0, r, hss⟩ :=
      select_sender_spec mem hRows hs now
    have hsel := hss.sel
    have hsim0 := hss.sim
    have hse0 := hss.send_error
    have hclr_def := hss.cleared
    have hidem := hss.idem
    have hm := hss.found
    have hse0' : s0.send_error = none := hse0.trans hse
    rcases r with _ | at'
    · refine ⟨none, { s0 with chosen := core.num.Usize.MAX },
        { prepare := ?_,
          sim := (by
                   refine sim_frame hsim0 [.chosen] [] (by sim_same) (by sim_kept) ?_
                   sim_rest),
          clears_deferral := (fun _ h1 h2 => hclr_def h1 h2),
          idle := (fun _ _ _ => ⟨hse0', herrs, hm⟩),
          ready := (fun _ h => by cases h),
          kept := hss.kept,
          send_error := hse0,
          deferred_at := fun _ => hss.deferred_at,
          fresh := fun _ h => by cases h }⟩
      unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      simp only [hse, bind_ok]
      rw [hsel]; simp
    · obtain ⟨hatn, sock, hsock, hne⟩ := hm
      obtain ⟨g, hg, hgn, hperm⟩ := hsim0.rows
      obtain ⟨es, met, pay, htq⟩ := (hg at' sock hatn hsock).tx
      have hv := htq.view
      have hcap := htq.cap
      have hfa := htq.sends
      cases es with
      | nil =>
        exfalso; apply hne; apply UScalar.eq_of_val_eq; simpa using hv.len
      | cons m rest =>
        generalize hgk : g at'.val = g0 at hfa
        cases hfa with
        | cons hsendOf hrestfa =>
          have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
          have hfirst : Udp.first mem s0 at' = ok (some m) := by
            exact (first_effect mem _ _ _).mpr (.socket hsock hfr)
          have hB := hsim0.boot.mode
          have hrow0 : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s0.rows i = ok o := fun i => by
            obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s0.rows i; exact ⟨o, hrowAt.row⟩
          have hunsp : unspecified_source mem m s0.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
            rw [← UdpLayerMemory.with_boot mem hB]; exact unspecified_source_spec mem c.boot m s0.bootstrap hsim0.bootstrapMode
          by_cases hU : (unspecOf m.entry && acquiringOf c.boot) = true
          · -- Queued from 0.0.0.0 under the bootstrap permission: `prepare_unspecified`.
            have hus : unspecified_source mem m s0.bootstrap = ok true := by rw [hunsp, hU]
            obtain ⟨b, hb, hbv⟩ : ∃ b, Udp.sendable_unspecified mem s0 m = ok b ∧
                (b = true ↔ (bootOf m.entry && acquiringOf c.boot) = true ∧ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst s0.rows n m ∧
                  fits_family m.remote m.len s0.size4_max s0.size6_max = ok true) := by
              rw [← UdpLayerMemory.with_boot mem hB]; exact sendable_unspecified_spec mem c.boot s0 hsim0.bootstrapMode m n
                hsim0.count hrow0
            cases b
            · -- Not sendable: `prepare` returns `none`, and `pull` refuses it, never `Nothing`.
              obtain ⟨o', back, hrowAt⟩ := hRows.law.agree s0.rows at'
              have hr' := hrowAt.row
              have hrm := hrowAt.row_mut
              rw [hsock, Result.ok.injEq] at hr'; subst hr'
              obtain ⟨q', hpop, hv'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
              have href := refuse_spec mem
                ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' sock back hrm q' hpop
              refine ⟨none, { s0 with chosen := core.num.Usize.MAX },
                  { prepare := ?_,
                    sim := (by
                             refine sim_frame hsim0 [.chosen] [] (by sim_same) (by sim_kept) ?_
                             sim_rest),
                    clears_deferral := (fun _ h1 h2 => hclr_def h1 h2),
                    idle := fun _ s'' hpull => ?_,
                    ready := (fun _ h => by cases h),
                    kept := hss.kept,
                    send_error := hse0,
                    deferred_at := fun _ => hss.deferred_at,
                    fresh := fun _ h => by cases h }⟩
              · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
                simp only [hse, bind_ok]
                rw [hsel]; simp [hfirst, hus, Udp.prepare_unspecified, hb]
              · exfalso
                have hs4 := hsim0.config.source4
                have hs6 := hsim0.config.source6
                have hA0 := hsim0.config.addresses
                have hsel' := hidem { s0 with chosen := core.num.Usize.MAX } rfl rfl rfl
                have hfirst' : Udp.first mem
                    { s0 with chosen := core.num.Usize.MAX } at' = ok (some m) := hfirst
                have hb' : Udp.sendable_unspecified mem { s0 with chosen := core.num.Usize.MAX } m = ok false := hb
                obtain ⟨sock'', hck, -⟩ := check_source_row (c := c) mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
                  { sock with tx := q', wait_v6 := .None } ⟨rest, met, pay, { view := hv', cap := hcap, sends := hrestfa }⟩ mem.AddressListInst s0.addresses hA0 s0.source4 s0.source6 hs4 hs6
                obtain ⟨o2, back2, hrowAt⟩ := hRows.law.agree (back (some { sock with tx := q', wait_v6 := .None })) at'
                have hr2 := hrowAt.row
                have hrm2 := hrowAt.row_mut
                have hr2' : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some { sock with tx := q', wait_v6 := .None })) at' =
                    ok (some { sock with tx := q', wait_v6 := .None }) := by
                  have hwrit := hRows.law.write s0.rows at' sock back hrm { sock with tx := q', wait_v6 := .None }
                  have hrows := hwrit.rows
                  rw [hrows]; simp
                rw [hr2', Result.ok.injEq] at hr2; subst hr2
                obtain ⟨fit, hfit, -⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
                obtain ⟨r, st, hun⟩ : ∃ r st, Udp.unsendable mem ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD)
                    at' now = ok (.Up r, st) := by
                  have hfit' : fits_family m.remote m.len
                      ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD).size4_max
                      ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD).size6_max = ok fit := hfit
                  cases fit <;>
                    exact ⟨_, _, (unsendable_effect mem _ _ _ _ _).mpr
                      (.checked (.unspecified ((first_copy_ok mem _ _ _).mpr hfirst') hus hfit') (.dropped href) (.some hrm2 hck))⟩
                have hpull' := hpull
                rw [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at hpull'
                dsimp only at hpull'
                unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at hpull'
                rw [hse0'] at hpull' hsel' hfirst' hb' hun
                simp only [bind_ok] at hpull'
                rw [hsel'] at hpull'
                simp [hfirst', hus, hb', hun] at hpull'
            · -- Sendable: from 0.0.0.0, marked as part of the host's address initialization.
              obtain ⟨hUb, hbn, hfam⟩ := hbv.1 rfl
              have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
                obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
                rw [hfam, Result.ok.injEq] at hb2
                exact hb2v hb2.symm
              obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
                simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
              obtain ⟨l, hl⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
                unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
              obtain ⟨rq, hrq⟩ : ∃ rq, send_of m.local m.remote m.entry i true = ok rq := by
                unfold send_of; split <;> simp [hl]
              have hile : i.val ≤ 65535 := by
                have := UdpLayerSend.header_val
                simp only [Udp.maxLength] at hsmall; omega
              have hun1 : bootOf m.entry = true := by
                simp only [Bool.and_eq_true] at hUb; exact hUb.1
              have hB' : mem.BOOTSTRAP = ok .Acquiring := by
                rw [hB]
                simp only [Bool.and_eq_true] at hU
                cases hcb : c.boot with
                | Acquiring => rfl
                | Off => rw [hcb] at hU; simp [acquiringOf] at hU
              refine ⟨some (UdpBuild.header i rq), { s0 with chosen := at' },
                  { prepare := ?_,
                    sim := (by
                             refine sim_frame hsim0 [.chosen] [] (by sim_same) (by sim_kept) ?_
                             sim_rest),
                    clears_deferral := (fun _ h1 h2 => hclr_def h1 h2),
                    idle := (fun h => by cases h),
                    ready := fun hd hhd => ?_,
                    kept := hss.kept,
                    send_error := hse0,
                    deferred_at := fun _ => hss.deferred_at,
                    fresh := fun _ _ sock hsock hd => hss.fresh at' rfl sock hsock hd }⟩
              · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
                simp only [hse, bind_ok]
                rw [hsel]
                simp [hfirst, hus, Udp.prepare_unspecified, hb, hi, hrq]
              · rw [Option.some.injEq] at hhd; subst hhd
                exact ⟨hile, hse0', at', sock, met, pay, m, rest, m.local, true, rfl, hatn, hsock, hv,
                  hfam, hi, hrq, rfl, Or.inr ⟨rfl, rfl, hun1, hB', hbn⟩⟩
          have hus : unspecified_source mem m s0.bootstrap = ok false := by rw [hunsp]; simpa using hU
          obtain ⟨b, hb, hbv⟩ := sendable_spec mem s0 m
          cases b
          · -- Not sendable: `prepare` returns `none`, and `pull` returns `Up`, never `Nothing`.
            obtain ⟨o', back, hrowAt⟩ := hRows.law.agree s0.rows at'
            have hr' := hrowAt.row
            have hrm := hrowAt.row_mut
            rw [hsock, Result.ok.injEq] at hr'; subst hr'
            obtain ⟨q', hpop, hv'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
            have href := refuse_spec mem
              ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' sock back hrm q' hpop
            refine ⟨none, { s0 with chosen := core.num.Usize.MAX },
                { prepare := ?_,
                  sim := (by
                           refine sim_frame hsim0 [.chosen] [] (by sim_same) (by sim_kept) ?_
                           sim_rest),
                  clears_deferral := (fun _ h1 h2 => hclr_def h1 h2),
                  idle := fun _ s'' hpull => ?_,
                  ready := (fun _ h => by cases h),
                  kept := hss.kept,
                  send_error := hse0,
                  deferred_at := fun _ => hss.deferred_at,
                  fresh := fun _ h => by cases h }⟩
            · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              simp only [hse, bind_ok]
              rw [hsel]; simp [hfirst, hus, hb]
            · exfalso
              have hs4 := hsim0.config.source4
              have hs6 := hsim0.config.source6
              have hA0 := hsim0.config.addresses
              have hf0 : fits_family m.remote m.len s0.size4_max s0.size6_max = ok false := by
                obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
                cases f
                · exact hf
                · exfalso
                  obtain ⟨ob, hob⟩ := hsendOf.outbound
                  have hent := hob.entry
                  have hsrc := hob.source
                  apply Bool.false_ne_true
                  apply hbv.2
                  refine ⟨?_, hf⟩
                  rcases hsrc with hck | hbs | hrv
                  · rcases hck.held with h0 | hoth
                    · right; rw [hs4, hs6]; exact h0
                    · left; rw [hent, hoth.2]; rfl
                  · exfalso; apply hU; rw [hent, hbs.unspecified, hbs.acquiring]; rfl
                  · exfalso; apply hU; rw [hent, hrv.revoked, hrv.boot.acquiring]; rfl
              have hsel' := hidem { s0 with chosen := core.num.Usize.MAX } rfl rfl rfl
              have hfirst' : Udp.first mem
                  { s0 with chosen := core.num.Usize.MAX } at' = ok (some m) := hfirst
              have hb' : Udp.sendable mem
                  { s0 with chosen := core.num.Usize.MAX } m = ok false := hb
              have hheld : Udp.held_source mem
                  ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD) m = ok false :=
                held_source_false_of_unfit _ _ m c.addrs hA0 hf0
              have haw : Udp.awaits_source mem
                  ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD) m = ok false :=
                awaits_source_false _ _ m hf0
              obtain ⟨sock'', hck, -⟩ := check_source_row (c := c) mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
                { sock with tx := q', wait_v6 := .None } ⟨rest, met, pay, { view := hv', cap := hcap, sends := hrestfa }⟩ mem.AddressListInst s0.addresses hA0 s0.source4 s0.source6 hs4 hs6
              obtain ⟨o2, back2, hrowAt⟩ := hRows.law.agree (back (some { sock with tx := q', wait_v6 := .None })) at'
              have hr2 := hrowAt.row
              have hrm2 := hrowAt.row_mut
              have hr2' : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some { sock with tx := q', wait_v6 := .None })) at' = ok (some { sock with tx := q', wait_v6 := .None }) := by
                have hwrit := hRows.law.write s0.rows at' sock back hrm { sock with tx := q', wait_v6 := .None }
                have hrows := hwrit.rows
                rw [hrows]; simp
              rw [hr2', Result.ok.injEq] at hr2; subst hr2
              have hun : Udp.unsendable mem
                  ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' now =
                  ok (.Up (.Sent (.Refused .DoesNotFit)),
                    ({ s0 with chosen := core.num.Usize.MAX, rows := back2 (some sock'') } : Udp X M P R AD)) := by
                exact (unsendable_effect mem _ _ _ _ _).mpr
                  (.checked (.specified ((first_copy_ok mem _ _ _).mpr hfirst') hus hheld haw hf0) (.dropped href) (.some hrm2 hck))
              have hpull' := hpull
              rw [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at hpull'
              dsimp only at hpull'
              unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at hpull'
              rw [hse0'] at hpull' hsel' hfirst' hb' hun
              simp only [bind_ok] at hpull'
              rw [hsel'] at hpull'
              simp [hfirst', hus, hb', hun] at hpull'
          · -- Sendable: prepare header for `emit` / `unsent`.
            have hs4 := hsim0.config.source4
            have hs6 := hsim0.config.source6
            have hA0 := hsim0.config.addresses
            have hcfg := hsim0.config.cfg_ok
            obtain ⟨-, hfam⟩ := hbv.1 rfl
            have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
              obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
              rw [hfam, Result.ok.injEq] at hb2
              exact hb2v hb2.symm
            obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
              simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
            have haddrR : resolved m.local s0.source4 s0.source6 = ok m.local := by
              obtain ⟨ob', hob'⟩ := hsendOf.outbound
              have hent := hob'.entry
              have hsrc := hob'.source
              rcases hsrc with hck | hbs | hrv
              · rw [hs4, hs6]; exact hck.resolved
              · exact absurd (show (unspecOf m.entry && acquiringOf c.boot) = true by
                  rw [hent, hbs.unspecified, hbs.acquiring]; rfl) hU
              · exact absurd (show (unspecOf m.entry && acquiringOf c.boot) = true by
                  rw [hent, hrv.revoked, hrv.boot.acquiring]; rfl) hU
            obtain ⟨l, hl⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
              unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
            obtain ⟨rq, hrq⟩ : ∃ rq, send_of m.local m.remote m.entry i false = ok rq := by
              unfold send_of; split <;> simp [hl]
            have hile : i.val ≤ 65535 := by
              have := UdpLayerSend.header_val
              simp only [Udp.maxLength] at hsmall; omega
            refine ⟨some (UdpBuild.header i rq), { s0 with chosen := at' },
                { prepare := ?_,
                  sim := (by
                           refine sim_frame hsim0 [.chosen] [] (by sim_same) (by sim_kept) ?_
                           sim_rest),
                  clears_deferral := (fun _ h1 h2 => hclr_def h1 h2),
                  idle := (fun h => by cases h),
                  ready := fun hd hhd => ?_,
                  kept := hss.kept,
                  send_error := hse0,
                  deferred_at := fun _ => hss.deferred_at,
                  fresh := fun _ _ sock hsock hd => hss.fresh at' rfl sock hsock hd }⟩
            · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              simp only [hse, bind_ok]
              rw [hsel]
              simp [hfirst, hus, hb, haddrR, hi, hrq]
            · rw [Option.some.injEq] at hhd; subst hhd
              exact ⟨hile, hse0', at', sock, met, pay, m, rest, m.local, false, rfl, hatn, hsock, hv,
                hfam, hi, hrq, rfl, Or.inl ⟨rfl, fun b hb' => by
                  rw [hB, Result.ok.injEq] at hb'; subst hb'; simpa using hU, haddrR⟩⟩

end UdpLayerSim
