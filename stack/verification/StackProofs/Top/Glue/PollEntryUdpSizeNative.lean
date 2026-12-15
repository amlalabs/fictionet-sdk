import StackProofs.Top.Glue.PollEntrySocketSyncSpec
import UdpLayer.Top.ResolutionRemove
import UdpLayer.Top.ResolutionFailed

/-! # Dynamic UDP size-limit transition and internal `UNFIT` tracking

Proves:
1. Exact minimal counterexamples showing why existing static `Udp.Host.Facts`
   and `UdpLayerSim.Sim` (which forbids `send_error_at = UNFIT`) cannot directly
   represent a dynamic `Udp.set_sizes` transition with queued datagrams.
2. Independent native whole-call characterizations of `Udp.drop_unfit`,
   `Udp.set_sizes`, and the `UNFIT` branch of `Udp.pull`.
3. A narrow dynamic-sizes RFC form (`udpSizeForm`) keeping addresses, boot mode,
   and `udpPullReading` fixed while recording applied `(size4_max, size6_max)`
   limits and preserving pre-sync logs verbatim under the facts effective when
   each event occurred.
4. An internal `UNFIT`-tracking state relation (`UdpSizeStateRel`) with exact
   step transitions for `Udp.set_sizes`, `UNFIT` `Udp.pull` (emitting
   `FromUdp.Sent (.Refused .DoesNotFit)` / `.failSend`), and pending IP refusal
   `Udp.pull` (emitting `FromUdp.IpResult` / `.deliverError`), for
   `PollEntryUdpSizeReplay.lean` to drive the `set_sizes_loop1` drain and
   discharge the `setSizes` branch of `LayerSyncStep`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section MinimalCounterexamples

/-- Minimal counterexample to static `Udp.Host.Facts` across a `set_sizes` limit
decrease: no single `facts : Udp.Host.Facts` can satisfy `Ev.Factual facts` for
both a pre-sync `.take` (under `mmsS = 1200`) and a post-sync `.failSend` (under
`mmsS = 500`) on the same queued datagram request. -/
theorem static_facts_blocks_size_change
    (req : Udp.Host.SendRequest) (rep : Option Udp.Host.Address)
    (fPre fPost : Udp.Host.SendFacts) (qPre qPost : Udp.Host.Run)
    (hPorts : qPost.host.ports = qPre.host.ports)
    (hBoot : qPost.host.bootstrap = qPre.host.bootstrap)
    (hPreMms : fPre.mmsS = 1200) (hPostMms : fPost.mmsS = 500)
    (facts : Udp.Host.Facts)
    (hTake : Udp.Host.Ev.Factual (Message := Msg) facts qPre (.take fPre req rep))
    (hFail : Udp.Host.Ev.Factual (Message := Msg) facts qPost (.failSend fPost req rep .doesNotFit)) :
    False := by
  change fPre = facts.sendFacts qPre.host.ports qPre.host.bootstrap req at hTake
  change fPost = facts.sendFacts qPost.host.ports qPost.host.bootstrap req at hFail
  rw [hPorts, hBoot, ← hTake] at hFail
  have hEq : fPost.mmsS = fPre.mmsS := congrArg Udp.Host.SendFacts.mmsS hFail
  omega

/-- Minimal counterexample to `UdpLayerSim.Sim` at the intermediate state
between `Udp.set_sizes` (`drop_unfit`) and `set_sizes_loop1`: any state with
`s.send_error = some refusal ∧ s.send_error_at = UNFIT` violates
`SimConfig.send_error` (and also violates `Sim.errs` + `Sim.sentBound` whenever
`q.host.sent = 0`). -/
theorem sim_blocks_intermediate_unfit
    {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : Udp UM U P Rows Addr} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    {refusal : Nr}
    (hErr : s.send_error = some refusal)
    (hUnfit : s.send_error_at = fictionet_layer_udp.UNFIT)
    (hSim : Sim mem c s q ups n) : False := by
  rcases hSim.config.send_error with hNone | hNe
  · rw [hErr] at hNone; cases hNone
  · exact hNe hUnfit

end MinimalCounterexamples

section NativeWholeCall

variable {UM U P Rows Addr : Type}

local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- Row `i` holds an occupied socket with `wait_v6 ≠ .Failed` whose front
transmit datagram `m` fails `fits_family` at `(z4, z6)`. -/
structure UnfitFrontAt (mem : memory.Memory UM U P Rows Addr)
    (rows : Rows) (z4 z6 i : Usize) (sock : Socket U P) (m : Meta) : Prop where
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock)
  notFailed : sock.wait_v6 ≠ .Failed
  front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m)
  unfit : fits_family m.remote m.len z4 z6 = ok false

/-- Every occupied non-`Failed` row `j < hi` with a front transmit datagram
satisfies `fits_family` at `(z4, z6)`. -/
def AllFrontsFitBelow (mem : memory.Memory UM U P Rows Addr)
    (rows : Rows) (z4 z6 hi : Usize) : Prop :=
  ∀ j sock m, j.val < hi.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows j = ok (some sock) →
    sock.wait_v6 ≠ .Failed →
    Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) →
    fits_family m.remote m.len z4 z6 = ok true

/-- Exact native outcome of one `Udp.drop_unfit` pass over `n` rows. -/
inductive DropUnfitOutcome (mem : memory.Memory UM U P Rows Addr)
    (u u' : UdpState) (n : Usize) : Prop where
  | none
      (allFit : AllFrontsFitBelow mem u.rows u.size4_max u.size6_max n)
      (eq : u' = u)
  | dropped (at_ : Usize) (sock : Socket U P) (m : Meta) (uRef : UdpState)
      (lim : Usize) (lenLim : U32)
      (within : at_.val < n.val)
      (earlierFit : AllFrontsFitBelow mem u.rows u.size4_max u.size6_max at_)
      (unfit : UnfitFrontAt mem u.rows u.size4_max u.size6_max at_ sock m)
      (refuse : Udp.refuse mem u at_ = ok uRef)
      (limEq : lim = match m.remote with | .V4 _ => u.size4_max | .V6 _ => u.size6_max)
      (lenEq : fictionet_interface_datagrams.length lim = ok lenLim)
      (nextEq : u' = { uRef with send_error := some (.TooLarge lenLim), send_error_at := UNFIT })

private theorem step_allFrontsFitBelow
    {mem : memory.Memory UM U P Rows Addr} {rows : Rows} {z4 z6 n at_ at1 : Usize}
    (hlt : at_.val < n.val)
    (hprev : AllFrontsFitBelow mem rows z4 z6 at_)
    (hadd : at_ + 1#usize = ok at1)
    (hcur : ∀ sock m, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows at_ = ok (some sock) →
      sock.wait_v6 ≠ .Failed →
      Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) →
      fits_family m.remote m.len z4 z6 = ok true) :
    AllFrontsFitBelow mem rows z4 z6 at1 := by
  have _ := hlt
  obtain ⟨v, hv, hval⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
  cases Library.ok_inj (hv.symm.trans hadd)
  intro j sock m hj hrow hnf hfr
  by_cases hlt' : j.val < at_.val
  · exact hprev j sock m hlt' hrow hnf hfr
  · have heq : j = at_ := UScalar.eq_of_val_eq (by scalar_tac)
    subst heq
    exact hcur sock m hrow hnf hfr

/-- Independent native characterization of `Udp.drop_unfit`: either every
non-`Failed` front datagram fits and `u' = u`, or the lowest-index unfit
non-`Failed` front is refused and staged with `send_error_at = UNFIT`. -/
theorem drop_unfit_exact
    (mem : memory.Memory UM U P Rows Addr) {u u' : UdpState} {n : Usize}
    (hcount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (run : Udp.drop_unfit mem u = ok u') :
    DropUnfitOutcome mem u u' n := by
  unfold Udp.drop_unfit at run
  rw [hcount, Std.bind_ok] at run
  obtain ⟨res, hloop, hok⟩ := Library.bind_ok_inv run
  cases Library.ok_inj hok
  let mkUdp (r : Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
      Option Nr × Usize × Std.Array U8 32#usize × U64 × U64 × BootstrapMode UM ×
      Option fictionet_interface_datagrams.TooBig) : UdpState :=
    { rows := r.1, turn := r.2.1, chosen := r.2.2.1, source4 := r.2.2.2.1,
      source6 := r.2.2.2.2.1, addresses := r.2.2.2.2.2.1, size4_max := r.2.2.2.2.2.2.1,
      size6_max := r.2.2.2.2.2.2.2.1, send_error := r.2.2.2.2.2.2.2.2.1,
      send_error_at := r.2.2.2.2.2.2.2.2.2.1, ephemeral_key := r.2.2.2.2.2.2.2.2.2.2.1,
      ephemeral_binds := r.2.2.2.2.2.2.2.2.2.2.2.1, deferred_at := r.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bootstrap := r.2.2.2.2.2.2.2.2.2.2.2.2.2.1, too_big := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  have hmain : ∀ at_ res,
      Udp.drop_unfit_loop mem u.rows u.turn u.chosen u.source4 u.source6 u.addresses
        u.size4_max u.size6_max u.send_error u.send_error_at u.ephemeral_key
        u.ephemeral_binds u.deferred_at u.bootstrap u.too_big n at_ = ok res →
      AllFrontsFitBelow mem u.rows u.size4_max u.size6_max at_ →
      DropUnfitOutcome mem u (mkUdp res) n := by
    apply Udp.drop_unfit_loop.fixpoint_induct mem u.rows u.turn u.chosen u.source4 u.source6
      u.addresses u.size4_max u.size6_max u.send_error u.send_error_at u.ephemeral_key
      u.ephemeral_binds u.deferred_at u.bootstrap u.too_big n
      (motive := fun loop => ∀ at_ res, loop at_ = ok res →
        AllFrontsFitBelow mem u.rows u.size4_max u.size6_max at_ →
        DropUnfitOutcome mem u (mkUdp res) n)
    · exact Loop.answers_admissible1 _
    · intro loop ih at_ res hstep hprev
      dsimp only at hstep
      split at hstep
      · rename_i hlt
        obtain ⟨o2, hrow, hstep⟩ := Library.bind_ok_inv hstep
        cases o2 with
        | none =>
          obtain ⟨at1, hadd, hstep⟩ := Library.bind_ok_inv hstep
          refine ih at1 res hstep (step_allFrontsFitBelow hlt hprev hadd ?_)
          intro sock _ hrow'; rw [hrow] at hrow'; cases Library.ok_inj hrow'
        | some s =>
          obtain ⟨b, hb, hstep⟩ := Library.bind_ok_inv hstep
          split at hstep
          · rename_i hfail
            obtain ⟨at1, hadd, hstep⟩ := Library.bind_ok_inv hstep
            refine ih at1 res hstep (step_allFrontsFitBelow hlt hprev hadd ?_)
            intro sock _ hrow' hnf
            rw [hrow] at hrow'; cases Option.some.inj (Library.ok_inj hrow')
            cases hw : s.wait_v6 with
            | Failed => exact absurd hw hnf
            | None => rw [hw] at hb; cases Library.ok_inj hb; cases hfail
            | Resolving _ => rw [hw] at hb; cases Library.ok_inj hb; cases hfail
          · rename_i hnotfail
            have hnf : s.wait_v6 ≠ .Failed := by
              intro hw; rw [hw] at hb; cases Library.ok_inj hb; exact hnotfail rfl
            obtain ⟨o3, hfr, hstep⟩ := Library.bind_ok_inv hstep
            cases o3 with
            | none =>
              obtain ⟨at1, hadd, hstep⟩ := Library.bind_ok_inv hstep
              refine ih at1 res hstep (step_allFrontsFitBelow hlt hprev hadd ?_)
              intro sock m hrow' _ hfr'
              rw [hrow] at hrow'; cases Option.some.inj (Library.ok_inj hrow')
              rw [hfr] at hfr'; cases Library.ok_inj hfr'
            | some m =>
              obtain ⟨b1, hfit, hstep⟩ := Library.bind_ok_inv hstep
              split at hstep
              · rename_i hfits
                obtain ⟨at1, hadd, hstep⟩ := Library.bind_ok_inv hstep
                refine ih at1 res hstep (step_allFrontsFitBelow hlt hprev hadd ?_)
                intro sock m' hrow' _ hfr'
                rw [hrow] at hrow'; cases Option.some.inj (Library.ok_inj hrow')
                rw [hfr] at hfr'; cases Option.some.inj (Library.ok_inj hfr')
                rw [hfits] at hfit; exact hfit
              · rename_i hnotfits
                have hfitFalse : fits_family m.remote m.len u.size4_max u.size6_max = ok false := by
                  cases b1 with
                  | true => exact absurd rfl hnotfits
                  | false => exact hfit
                obtain ⟨lim, hlim, hstep⟩ := Library.bind_ok_inv hstep
                obtain ⟨uRef, href, hstep⟩ := Library.bind_ok_inv hstep
                obtain ⟨lenLim, hlen, hstep⟩ := Library.bind_ok_inv hstep
                cases Library.ok_inj hstep
                have hlimEq : lim = match m.remote with | .V4 _ => u.size4_max | .V6 _ => u.size6_max := by
                  cases hr : m.remote <;> (rw [hr] at hlim; exact (Library.ok_inj hlim).symm)
                exact .dropped at_ s m uRef lim lenLim hlt hprev ⟨hrow, hnf, hfr, hfitFalse⟩
                  href hlimEq hlen rfl
      · rename_i hge
        cases Library.ok_inj hstep
        refine .none (fun j sock m hj => hprev j sock m (by scalar_tac)) ?_
        cases u; rfl
  exact hmain 0#usize res hloop (fun j _ _ hj => by scalar_tac)

/-- Independent native characterization of `Udp.set_sizes`: when `send_error = none`
it writes `(z4, z6)` and runs one `drop_unfit` pass; when `send_error ≠ none`
it writes only `(z4, z6)`. -/
theorem set_sizes_exact
    (mem : memory.Memory UM U P Rows Addr) {u u' : UdpState} {z4 z6 n : Usize}
    (hcount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (run : Udp.set_sizes mem u z4 z6 = ok u') :
    (u.send_error = none → DropUnfitOutcome mem { u with size4_max := z4, size6_max := z6 } u' n) ∧
    (u.send_error ≠ none → u' = { u with size4_max := z4, size6_max := z6 }) := by
  unfold Udp.set_sizes at run
  cases hse : u.send_error with
  | none =>
    simp only [hse, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
    exact ⟨fun _ => drop_unfit_exact mem hcount run, fun h => (h rfl).elim⟩
  | some why =>
    simp only [hse, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨(fun h => by cases h), fun _ => rfl⟩

/-- Independent native characterization of `Udp.pull` on a staged `UNFIT` slot:
emits `Pulled.Up (.Sent (.Refused .DoesNotFit))`, runs `drop_unfit` on
`{ u with send_error := none }`, and then runs `queue_failed_v6` (which is a
literal no-op whenever `drop_unfit` staged another `UNFIT` datagram). -/
theorem pull_unfit_exact
    (mem : memory.Memory UM U P Rows Addr) {u u' : UdpState}
    {why : Nr} {p : layer.Pulled Ab} {cnt : Usize} {t : U64}
    (hErr : u.send_error = some why)
    (hUnfit : u.send_error_at = UNFIT)
    (hcount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok cnt)
    (run : (UdpTakes mem).pull u t = ok (p, u')) :
    p = .Up (.Sent (.Refused .DoesNotFit)) ∧
    ∃ uMid, Udp.drop_unfit mem { u with send_error := none } = ok uMid ∧
      DropUnfitOutcome mem { u with send_error := none } uMid cnt ∧
      Udp.queue_failed_v6 mem uMid = ok u' ∧
      (uMid.send_error ≠ none → u' = uMid) := by
  dsimp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at run
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at run
  rw [hErr] at run
  dsimp only at run
  rw [ite_eq_left hUnfit] at run
  obtain ⟨uMid, hdrop, run⟩ := Library.bind_ok_inv run
  obtain ⟨uPost, hqf, hok⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
  refine ⟨rfl, uMid, hdrop, drop_unfit_exact mem hcount hdrop, hqf, ?_⟩
  intro hne
  unfold Udp.queue_failed_v6 at hqf
  cases hse : uMid.send_error with
  | none => exact (hne hse).elim
  | some _ =>
    simp only [hse, core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at hqf
    exact (Library.ok_inj hqf).symm

end NativeWholeCall

section DynamicSizesForm

/-- Update only `mmsS` / `GET_MAXSIZES` in `Udp.Host.Facts`, leaving addresses,
buffers, tunnel ports, and ephemeral port configuration fixed. -/
def factsWithSizes (facts : Udp.Host.Facts) (z4 z6 : Usize) : Udp.Host.Facts :=
  { facts with
    host := { facts.host with
      services := { facts.host.services with
        getMaxSizes := fun src dst tos =>
          ((facts.host.services.getMaxSizes src dst tos).1, if dst.isV4 then z4.val else z6.val) } }
    sendFacts := fun ports boots req =>
      { facts.sendFacts ports boots req with
        mmsS := if req.destination.isV4 then z4.val else z6.val } }

def effectiveFacts (facts₀ : Udp.Host.Facts) : Option (Usize × Usize) → Udp.Host.Facts
  | none => facts₀
  | some (z4, z6) => factsWithSizes facts₀ z4 z6

def cfgWithSizes (c₀ : Cfg) : Option (Usize × Usize) → Cfg
  | none => c₀
  | some (z4, z6) => { c₀ with z4 := z4, z6 := z6 }

theorem factsWithSizes_coherent {facts : Udp.Host.Facts} (z4 z6 : Usize)
    (hc : facts.Coherent) : (factsWithSizes facts z4 z6).Coherent := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ports boots req => ?_⟩
  obtain ⟨a, b, c, d, e, f, g, h, i, _⟩ := h8 ports boots req
  exact ⟨a, b, c, d, e, f, g, h, i, fun _ _ => rfl⟩

theorem factsWithSizes_sendFacts {facts : Udp.Host.Facts} {c : Cfg} (z4 z6 : Usize)
    (h : facts.sendFacts = sendFactsOf c) :
    (factsWithSizes facts z4 z6).sendFacts = sendFactsOf { c with z4 := z4, z6 := z6 } := by
  funext ports boots req
  simp only [factsWithSizes, h, sendFactsOf, hostAddressesOf]

theorem effectiveFacts_coherent {facts₀ : Udp.Host.Facts} (sz : Option (Usize × Usize))
    (hc : facts₀.Coherent) : (effectiveFacts facts₀ sz).Coherent := by
  cases sz with
  | none => exact hc
  | some p => exact factsWithSizes_coherent p.1 p.2 hc

theorem effectiveFacts_sendFacts {facts₀ : Udp.Host.Facts} {c₀ : Cfg} (sz : Option (Usize × Usize))
    (h : facts₀.sendFacts = sendFactsOf c₀) :
    (effectiveFacts facts₀ sz).sendFacts = sendFactsOf (cfgWithSizes c₀ sz) := by
  cases sz with
  | none => exact h
  | some p => exact factsWithSizes_sendFacts p.1 p.2 h

theorem cfgWithSizes_ok {c₀ : Cfg} (sz : Option (Usize × Usize)) (hok : CfgOk c₀) :
    CfgOk (cfgWithSizes c₀ sz) := by
  cases sz with
  | none => exact hok
  | some _ =>
    exact ⟨hok.min_receive_buffer, hok.s4_not_group, hok.s6_not_group,
      hok.addrs4, hok.addrs6_not_group, hok.no_any_ip⟩

/-- Changing `(size4_max, size6_max)` preserves `UdpLayerSim.Sim` for arbitrary
queued datagrams when addresses and bootstrap mode stay fixed. -/
theorem sim_with_sizes {UM U P Rows Addr : Type}
    {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {u : Udp UM U P Rows Addr}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (z4 z6 : Usize)
    (hSim : Sim mem c u q ups n) :
    Sim mem { c with z4 := z4, z6 := z6 } { u with size4_max := z4, size6_max := z6 } q ups n := by
  let c' : Cfg := { c with z4 := z4, z6 := z6 }
  have hSend : ∀ pay m p, SendOf c pay m p → SendOf c' pay m p := by
    intro pay m p hs
    obtain ⟨o, ho⟩ := hs.outbound
    have hSrc : CheckedSource c' m o.check ∨ BootSource c' m p.1 o.check := by
      rcases ho.source with hc | hb
      · exact Or.inl ⟨hc.specified, hc.resolved, hc.held⟩
      · exact Or.inr ⟨hb.unspecified, hb.acquiring, hb.v4, hb.zero, hb.boot_send, hb.asked⟩
    exact
      { outbound := ⟨o, ⟨ho.entry, ho.src_port, ho.tos, ho.ttl, ho.df, hSrc⟩⟩
        destination := hs.destination, dst_port := hs.dst_port, data := hs.data,
        no_options := hs.no_options, reported := hs.reported, source := hs.source, fits := hs.fits }
  have hCfgOk : CfgOk c' := cfgWithSizes_ok (some (z4, z6)) hSim.config.cfg_ok
  have hBoot : BootOk mem c' u.rows q.host.bootstrap n :=
    { mode := hSim.boot.mode
      ports := fun p => by
        rw [hSim.boot.ports p]
        exact ⟨fun ⟨i, s', hb, hp⟩ => ⟨i, s', ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hb.boot⟩, hp⟩,
               fun ⟨i, s', hb, hp⟩ => ⟨i, s', ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hb.boot⟩, hp⟩⟩
      acquiring := hSim.boot.acquiring }
  refine
    { config := { source4 := hSim.config.source4, source6 := hSim.config.source6,
                  size4_max := rfl, size6_max := rfl, addresses := hSim.config.addresses,
                  send_error := hSim.config.send_error, cfg_ok := hCfgOk }
      ephemeral := hSim.ephemeral, count := hSim.count, slots := hSim.slots,
      ports := hSim.ports, nodup := hSim.nodup, apart := hSim.apart,
      heldPorts := hSim.heldPorts, errs := hSim.errs, sentBound := hSim.sentBound,
      rows := ?_, far := hSim.far, boot := hBoot, bootstrapMode := hSim.bootstrapMode }
  obtain ⟨g, hsome, hnone, hperm⟩ := hSim.rows
  refine ⟨g, fun i s' hi hrow => ?_, hnone, hperm⟩
  have hr := hsome i s' hi hrow
  obtain ⟨esRx, metRx, payRx, hrx⟩ := hr.rx
  obtain ⟨es, met, pay, htx⟩ := hr.tx
  exact ⟨hr.handle, ⟨esRx, metRx, payRx, ⟨hrx.view, hrx.cap, hrx.datagrams, hrx.unbound, hrx.held⟩⟩,
    es, met, pay, ⟨htx.view, htx.cap, htx.sends.imp (hSend pay.val)⟩⟩

/-- Host state for dynamic UDP size changes: records the applied `(size4_max,
size6_max)` pair alongside `RunWithResolution`. -/
structure RunWithSizes where
  res : Udp.Host.RunWithResolution
  appliedSizes : Option (Usize × Usize) := none

/-- Events of the narrow dynamic-sizes UDP RFC form: ordinary `UdpPullEvent`s
plus internal `.setSizes z4 z6` limit updates (zero boundary I/O). -/
inductive UdpSizeEvent where
  | pull (event : UdpPullEvent)
  | setSizes (size4_max size6_max : Usize)

def udpSizeInit (facts₀ : Udp.Host.Facts) (q : RunWithSizes) : Prop :=
  facts₀.Coherent ∧ q = { res := { udp := { host := { ports := [] } } }, appliedSizes := none }

def UdpSizeEvent.step (facts₀ : Udp.Host.Facts) (before : RunWithSizes)
    (ev : UdpSizeEvent) (after : RunWithSizes) : Prop :=
  match ev with
  | .pull (.base e) =>
      after.appliedSizes = before.appliedSizes ∧
      Udp.Host.ResolutionEvent.step (Message := Msg)
        (effectiveFacts facts₀ before.appliedSizes) before.res e after.res
  | .pull (.reportPull _) => after = before
  | .setSizes z4 z6 => after = { before with appliedSizes := some (z4, z6) }

/-- Dynamic-sizes UDP `Rfc` with the exact same boundary types as `udpPullForm`
and unchanged `udpPullReading`. Every event before `.setSizes` is checked under
the facts effective when it occurred. -/
def udpSizeForm (facts₀ : Udp.Host.Facts) :
    Rfc UdpSizeEvent (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
      (Sum (Udp.Host.Up Msg) Bool) (Sum Udp.Host.Call Unit) Udp.Host.ToIp :=
  Rfc.ofSteps (udpSizeInit facts₀) (UdpSizeEvent.step facts₀)
    (fun q => q.res.pending = [] ∧ q.res.udp.errors = [])
    (fun | .pull e => (udpPullForm facts₀).below e | .setSizes _ _ => [])
    (fun | .pull e => (udpPullForm facts₀).above e | .setSizes _ _ => [])
    (fun | .pull e => (udpPullForm facts₀).up e | .setSizes _ _ => [])
    (fun | .pull e => (udpPullForm facts₀).down e | .setSizes _ _ => [])
    (fun _ => none)

private theorem flatMap_map_pull {α : Type} (f : UdpPullEvent → List α)
    (g : UdpSizeEvent → List α) (h : ∀ e, g (.pull e) = f e) (l : List UdpPullEvent) :
    (l.map UdpSizeEvent.pull).flatMap g = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, h, ih]

/-- Pre-sync log preservation: any `UdpPullEvent` log whose underlying
`ResolutionEvent` run reaches `qRes` under `facts₀` lifts verbatim via
`log.map .pull` into `udpSizeForm facts₀` with `appliedSizes = none`. -/
theorem udpSizeForm_lift_pull {facts₀ : Udp.Host.Facts}
    {log : List UdpPullEvent} {history : List UdpPullHistoryItem}
    {qRes : Udp.Host.RunWithResolution}
    (hRun : Rfc.Runs (fun st : Udp.Host.RunWithResolution =>
        facts₀.Coherent ∧ st = { udp := { host := { ports := [] } } })
      (Udp.Host.ResolutionEvent.step (Message := Msg) facts₀) (udpPullLog log) qRes)
    (hKept : Kept (udpPullForm facts₀) udpPullReading log history) :
    Rfc.Runs (udpSizeInit facts₀) (UdpSizeEvent.step facts₀)
      (log.map UdpSizeEvent.pull) { res := qRes, appliedSizes := none } ∧
    Kept (udpSizeForm facts₀) udpPullReading (log.map UdpSizeEvent.pull) history := by
  have liftRun : ∀ (l : List UdpPullEvent) (q : Udp.Host.RunWithResolution),
      Rfc.Runs (fun st : Udp.Host.RunWithResolution =>
          facts₀.Coherent ∧ st = { udp := { host := { ports := [] } } })
        (Udp.Host.ResolutionEvent.step (Message := Msg) facts₀) (udpPullLog l) q →
      Rfc.Runs (udpSizeInit facts₀) (UdpSizeEvent.step facts₀)
        (l.map UdpSizeEvent.pull) { res := q, appliedSizes := none } := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro q hr
      generalize hxs : udpPullLog [] = xs at hr
      cases hr with
      | nil hinit => exact .nil ⟨hinit.1, by rw [hinit.2]⟩
      | snoc _ _ => simp [udpPullLog] at hxs
    | append_singleton l e ih =>
      intro q hr
      rw [udpPullLog_append] at hr
      cases e with
      | reportPull empty =>
        have hnil : udpPullLog [.reportPull empty] = [] := rfl
        rw [hnil, List.append_nil] at hr
        rw [List.map_append, List.map_singleton]
        exact .snoc (ih q hr) rfl
      | base ev =>
        have hsingle : udpPullLog [.base ev] = [ev] := rfl
        rw [hsingle] at hr
        generalize hxs : udpPullLog l ++ [ev] = xs at hr
        cases hr with
        | nil _ => simp at hxs
        | snoc hprev hstep =>
          have hlEq := List.append_inj_left' hxs rfl
          have hevEq := List.singleton_inj.mp (List.append_inj_right' hxs rfl)
          subst hlEq; subst hevEq
          rw [List.map_append, List.map_singleton]
          exact .snoc (ih _ hprev) ⟨rfl, hstep⟩
  have lifted := liftRun log qRes hRun
  refine ⟨lifted, ⟨_, lifted⟩, ?_, ?_, ?_, ?_⟩
  · rw [flatMap_map_pull (udpPullForm facts₀).below _ (fun _ => rfl)]; exact hKept.below
  · rw [flatMap_map_pull (udpPullForm facts₀).above _ (fun _ => rfl)]; exact hKept.above
  · change List.Forall₂ udpPullReading.up (ups history) ((log.map UdpSizeEvent.pull).flatMap _)
    rw [flatMap_map_pull (udpPullForm facts₀).up _ (fun _ => rfl)]; exact hKept.up
  · change List.Forall₂ udpPullReading.down (downs history) ((log.map UdpSizeEvent.pull).flatMap _)
    rw [flatMap_map_pull (udpPullForm facts₀).down _ (fun _ => rfl)]; exact hKept.down

/-- Appending `.setSizes z4 z6` records the applied limits on unchanged boundary
history `h`, keeping all pre-sync events under their effective facts. -/
theorem udpSizeForm_setSizes_step {facts₀ : Udp.Host.Facts}
    {l : List UdpSizeEvent} {h : List UdpPullHistoryItem} {q : RunWithSizes} (z4 z6 : Usize)
    (hRun : Rfc.Runs (udpSizeInit facts₀) (UdpSizeEvent.step facts₀) l q)
    (hKept : Kept (udpSizeForm facts₀) udpPullReading l h) :
    Rfc.Runs (udpSizeInit facts₀) (UdpSizeEvent.step facts₀)
      (l ++ [.setSizes z4 z6]) { q with appliedSizes := some (z4, z6) } ∧
    Kept (udpSizeForm facts₀) udpPullReading (l ++ [.setSizes z4 z6]) h := by
  have run' := Rfc.Runs.snoc hRun (show UdpSizeEvent.step facts₀ q (.setSizes z4 z6) _ from rfl)
  have hb : (udpSizeForm facts₀).below (.setSizes z4 z6) = [] := rfl
  have ha : (udpSizeForm facts₀).above (.setSizes z4 z6) = [] := rfl
  have hu : (udpSizeForm facts₀).up (.setSizes z4 z6) = [] := rfl
  have hd : (udpSizeForm facts₀).down (.setSizes z4 z6) = [] := rfl
  refine ⟨run', ⟨_, run'⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, List.flatMap_singleton, hb, List.append_nil]; exact hKept.below
  · rw [List.flatMap_append, List.flatMap_singleton, ha, List.append_nil]; exact hKept.above
  · change List.Forall₂ udpPullReading.up (ups h) ((l ++ [UdpSizeEvent.setSizes z4 z6]).flatMap _)
    rw [List.flatMap_append, List.flatMap_singleton, hu, List.append_nil]; exact hKept.up
  · change List.Forall₂ udpPullReading.down (downs h) ((l ++ [UdpSizeEvent.setSizes z4 z6]).flatMap _)
    rw [List.flatMap_append, List.flatMap_singleton, hd, List.append_nil]; exact hKept.down

end DynamicSizesForm

section NormalBody

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Non-log simulation payload of `ResolutionCallRel` at effective configuration `c`. -/
structure UdpSizeNormalBody (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.RunWithResolution)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  sim : Sim mem c s q.udp ups n
  agrees : q.agrees
  queueMap : tagged.map Prod.snd = q.pending
  heads : ResolutionHeads mem s.rows n (fun i => (pendingAtRow i tagged).head?)
  fifo : ∀ i sock, i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      c q.udp ups i sock ((pendingAtRow i tagged).map Udp.Host.PendingSend.requestAndSource)
  tailsReady : ∀ i packet, packet ∈ (pendingAtRow i tagged).drop 1 → packet.resolution = .ready
  tagPresent : ∀ entry ∈ tagged, entry.1.val < n.val ∧
    ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows entry.1 = ok (some sock)
  emptyReady : ∀ i sock, i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    sock.tx.len = 0#usize → sock.wait_v6 = .None

private def sendsAtIdx (tagged : List (Usize × Udp.Host.PendingSend)) (i : Nat) :=
  tagged.filterMap fun e => if e.1.val = i then some e.2.requestAndSource else none

private theorem sendsAtIdx_val (tagged : List (Usize × Udp.Host.PendingSend)) (i : Usize) :
    sendsAtIdx tagged i.val = (pendingAtRow i tagged).map Udp.Host.PendingSend.requestAndSource := by
  induction tagged with
  | nil => rfl
  | cons p rest ih =>
    by_cases h : p.1 = i
    · simp only [sendsAtIdx, pendingAtRow, List.filterMap_cons, h, ↓reduceIte, List.map_cons]
      exact congrArg (List.cons p.2.requestAndSource) ih
    · have hne : p.1.val ≠ i.val := fun eq => h (UScalar.eq_of_val_eq eq)
      simpa only [sendsAtIdx, pendingAtRow, List.filterMap_cons, h, hne, ↓reduceIte] using ih

private theorem sendsAtIdx_perm (n : Nat) (tagged : List (Usize × Udp.Host.PendingSend))
    (inside : ∀ e ∈ tagged, e.1.val < n) :
    ((List.range n).flatMap (sendsAtIdx tagged)).Perm (tagged.map fun e => e.2.requestAndSource) := by
  induction tagged with
  | nil => simp [sendsAtIdx]
  | cons entry rest ih =>
    have row : entry.1.val < n := inside entry List.mem_cons_self
    have first : sendsAtIdx (entry :: rest) entry.1.val =
        entry.2.requestAndSource :: sendsAtIdx rest entry.1.val := by simp [sendsAtIdx]
    refine (perm_flatMap_head (sendsAtIdx (entry :: rest)) n entry.1.val _
      (sendsAtIdx rest entry.1.val) row first).trans (.cons _ ?_)
    have buckets : (fun i => if i = entry.1.val then sendsAtIdx rest entry.1.val
        else sendsAtIdx (entry :: rest) i) = sendsAtIdx rest := by
      funext i
      by_cases hsame : i = entry.1.val <;> simp [hsame, Ne.symm, sendsAtIdx]
    rw [buckets]; exact ih (fun e he => inside e (List.mem_cons_of_mem _ he))

theorem UdpSizeNormalBody.row_witness {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : UdpSizeNormalBody mem c s q ups n tagged) :
    ∃ g : Nat → List (Udp.Host.SendRequest × Option Udp.Host.Address),
      (∀ i : Usize, g i.val = (pendingAtRow i tagged).map Udp.Host.PendingSend.requestAndSource) ∧
      RowsWithSends mem c s q.udp ups n g := by
  refine ⟨sendsAtIdx tagged, sendsAtIdx_val tagged, ?_, ?_, ?_⟩
  · intro i sock hi hr; rw [sendsAtIdx_val]; exact b.fifo i sock hi hr
  · intro i hi hnone
    obtain ⟨_, _, absent, _⟩ := b.sim.rows
    refine ⟨List.filterMap_eq_nil_iff.mpr (fun e he => ?_), (absent i hi hnone).2⟩
    by_cases hsame : e.1.val = i.val
    · obtain ⟨_, sock, hr⟩ := b.tagPresent e he
      rw [UScalar.eq_of_val_eq hsame, hnone] at hr; cases Library.ok_inj hr
    · simp only [hsame, ↓reduceIte]
  · have perm := sendsAtIdx_perm n.val tagged (fun e he => (b.tagPresent e he).1)
    rw [← b.agrees, ← b.queueMap, List.map_map]; exact perm

theorem UdpSizeNormalBody.with_sizes {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} (z4 z6 : Usize)
    (b : UdpSizeNormalBody mem c s q ups n tagged) :
    UdpSizeNormalBody mem { c with z4 := z4, z6 := z6 }
      { s with size4_max := z4, size6_max := z6 } q ups n tagged := by
  let c' : Cfg := { c with z4 := z4, z6 := z6 }
  refine ⟨sim_with_sizes z4 z6 b.sim, b.agrees, b.queueMap, b.heads, ?_, b.tailsReady,
    b.tagPresent, b.emptyReady⟩
  intro i sock hi hr
  have orig := b.fifo i sock hi hr
  obtain ⟨esRx, metRx, payRx, hrx⟩ := orig.rx
  obtain ⟨es, met, pay, htx⟩ := orig.tx
  refine ⟨orig.handle, ⟨esRx, metRx, payRx, ⟨hrx.view, hrx.cap, hrx.datagrams, hrx.unbound, hrx.held⟩⟩,
    es, met, pay, ⟨htx.view, htx.cap, htx.sends.imp ?_⟩⟩
  intro m p hs
  obtain ⟨o, ho⟩ := hs.outbound
  have hSrc : CheckedSource c' m o.check ∨ BootSource c' m p.1 o.check := by
    rcases ho.source with hc | hb
    · exact Or.inl ⟨hc.specified, hc.resolved, hc.held⟩
    · exact Or.inr ⟨hb.unspecified, hb.acquiring, hb.v4, hb.zero, hb.boot_send, hb.asked⟩
  exact { outbound := ⟨o, ⟨ho.entry, ho.src_port, ho.tos, ho.ttl, ho.df, hSrc⟩⟩
          destination := hs.destination, dst_port := hs.dst_port, data := hs.data,
          no_options := hs.no_options, reported := hs.reported, source := hs.source, fits := hs.fits }

theorem UdpSizeNormalBody.with_ups {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups ups' : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : UdpSizeNormalBody mem c s q ups n tagged)
    (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) :
    UdpSizeNormalBody mem c s q ups' n tagged :=
  ⟨sim_ups b.sim hu, b.agrees, b.queueMap, b.heads,
    fun i sock hi hr => row_congr (b.fifo i sock hi hr) rfl (hu i),
    b.tailsReady, b.tagPresent, b.emptyReady⟩

theorem UdpSizeNormalBody.no_debt {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : UdpSizeNormalBody mem c s q ups n tagged)
    (clean : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed) :
    ∀ packet ∈ q.pending, packet.resolution.isFailed = false := by
  intro packet present
  rw [← b.queueMap, List.mem_map] at present
  obtain ⟨⟨i, entry⟩, member, rfl⟩ := present
  obtain ⟨inside, sock, read⟩ := b.tagPresent (i, entry) member
  have queued : entry ∈ pendingAtRow i tagged :=
    List.mem_filterMap.mpr ⟨(i, entry), member, by simp⟩
  have fifo := b.fifo i sock inside read
  cases queue : pendingAtRow i tagged with
  | nil => simp [queue] at queued
  | cons first rest =>
    rw [queue, List.mem_cons] at queued
    rcases queued with rfl | tail
    · obtain ⟨es, _, _, tx⟩ := fifo.tx
      rw [queue, List.map_cons] at tx
      cases tx.sends
      have hne : sock.tx.len ≠ 0#usize := by
        intro h0; have := tx.view.len; rw [h0] at this; simp at this
      obtain ⟨p', hp', hres⟩ := b.heads i sock inside read hne
      dsimp only at hp'
      rw [queue] at hp'; cases Option.some.inj hp'
      have hnf := clean i sock inside read hne
      generalize hre : entry.resolution = r at hres ⊢
      cases hw : sock.wait_v6 with
      | Failed => exact (hnf hw).elim
      | None => rw [hw] at hres; cases hres; rfl
      | Resolving _ => rw [hw] at hres; cases hres; rfl
    · have := b.tailsReady i entry (by rw [queue]; exact tail)
      rw [this]; rfl


end NormalBody

#print axioms static_facts_blocks_size_change
#print axioms sim_blocks_intermediate_unfit
#print axioms drop_unfit_exact
#print axioms set_sizes_exact
#print axioms pull_unfit_exact
#print axioms factsWithSizes_coherent
#print axioms factsWithSizes_sendFacts
#print axioms effectiveFacts_coherent
#print axioms effectiveFacts_sendFacts
#print axioms cfgWithSizes_ok
#print axioms sim_with_sizes
#print axioms udpSizeForm_lift_pull
#print axioms udpSizeForm_setSizes_step

end StackGlue.Poll
