import IpLayer.Lemmas.Queue.Front
import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.IpMeetsRfcAux.Prepare
import IpLayer.Top.Rfc.IpMeetsRfcAux.Arrive
import IpLayer.Top.Rfc.PreparedRefusal
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Top.Rfc.IpProgressAux
import IpLayer.Top.Rfc.ArrivalPre
import IpLayer.Top.Rfc.IpRefusedV6
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Effect.Ip.Deferred
import IpLayer.Effect.Ip.Unblocked
import LayerDeferred
import IpLayer.Top.Rfc.CallPathTooBig
import IpLayer.Lemmas.FitAfterAge
import IpLayer.Top.Rfc.Hosts
import IpLayer.Top.Rfc.NoticeLink
import IpLayer.Top.Rfc.NoticeAddress

/-! # IP layer top theorem against `rfc/ip` (`Whole.wholeAnyIds4`)

This file: `ip_meets_rfc_aux`, the `IpRelCore` refinement proof. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The ordinary two-event API is for transport requests. The interface's
one-way acquisition command has its own addressed replay. -/
def ipTransportApi (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Machines.Calls.Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
      RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer where
  admits _ request := match request with
    | .maxSizes _ | .pathTooBig _ => True
    | .acquiring _ | .loopback _ | .reassemblyTimeout _ | .anyIp _ | .gateway4 _ _ => False
  call s now request := match request with
    | .maxSizes q => do
      let sizes ← Ip.max_sizes4 mem s now q
      ok (.sizes sizes, s)
    | .pathTooBig report => do
      let written ← Ip.path_too_big mem s now report
      ok (.taken, written)
    | .acquiring _ | .loopback _ | .reassemblyTimeout _ | .anyIp _ | .gateway4 _ _ => fail .assertionFailure

theorem ip_meets_rfc_aux
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    {ct : Whole.State → Prop} (hH : HostsOf H c₀ e4 g4 g6) :
    Machines.Calls.MeetsRfc
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (IpLayerTop.ipTransportApi mem)
      (Whole.wholeAnyIds4 H ipChoices)
      RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen
      RfcFormIpReading.ipBack
      RfcFormIpReading.ipBackUp
      (IpRelHosts mem H c₀ e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val)
      (fun rd n => n = rd.bytes.val) true := by
  set r := Whole.wholeAnyIds4 H ipChoices
  set m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
  constructor
  · -- `kept`
    intro s l h ⟨_, _, _, _, hrq⟩
    exact hrq.kept
  · -- `arrive`
    intro s l h now b hrel
    obtain ⟨a, s', ran, hands, ⟨es, goal⟩ | left⟩ := ip_arrives mem H c₀ e4 g4 g6 hH now b hrel
    · exact ⟨a, s', ran, hands, .inl ⟨es, goal.rel, goal.at_clock, goal.on_time, goal.held_then, goal.refused⟩⟩
    · exact ⟨a, s', ran, hands, .inr left⟩
  · -- `call`: `Ip.max_sizes4`, or `Ip.path_too_big`
    intro s l h now qy' admitted hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    cases qy' with
    | acquiring _ | loopback _ | reassemblyTimeout _ | anyIp _ | gateway4 _ _ => exact (show False from admitted).elim
    | pathTooBig t =>
      obtain ⟨s', es, h1, h2, h3, h4⟩ := call_path_too_big mem H c₀ e4 g4 g6 now t ⟨c, e6, hc, q, hrq⟩
      exact ⟨.taken, s', es, by show (do let s' ← Ip.path_too_big mem s now t; ok (_, s')) = _; rw [h1, bind_tc_ok],
        h2, h3, h4⟩
    | maxSizes qy =>
      have hrunC := hrq.runs
      have hrun := hrq.runsInit
      have hinv := hrq.inv
      have hinv6 := hrq.v6_entries
      have hkept := hrq.kept
      have hnow_eq := hrq.now_eq
      obtain ⟨ans, hans_ok, hstep⟩ := max_sizes4_spec mem c e4 e6 g4 g6 s q now qy hinv hrq.aged
      let ev : Whole.Ev := .maxSizes ⟨false, natBytes 4 qy.1.val, natBytes 4 qy.2.1.val, qy.2.2.val⟩ ans.1.val ans.2.val
      obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig) (by not_sets_host) (.still rfl)
      have hrun' := hrun'C.runs
      have hkept' := kept_step (xs := [.above (.call (.maxSizes qy)), .up (.answer (.sizes ans))]) hrun' hkept
        (by simp [Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
              RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
              Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      refine ⟨.sizes ans, s, [ev], by simp [ipTransportApi, hans_ok],
        ⟨c, e6, hc, q, { runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_, aged := hrq.aged }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        onTime_of_runs mem H c e4 e6 g4 g6 s s l _ q q hrun hinv (HostIs.now (by assumption)) hrun' hinv _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')⟩
      rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  · -- `pull`
    intro s l h now hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    refine ⟨.Nothing, s, [], pull_spec mem s now,
      by simp only [List.append_nil, Machines.Calls.pulled]; exact ⟨c, e6, hc, q, hrq⟩,
      (fun _ h => by cases h),
      fun hrec => by simpa using hrec,
      fun _ h => by cases h⟩
  · -- `header`
    intro s l h rq hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    obtain ⟨o, hhs⟩ := header_spec mem c e4 e6 g4 g6 s q rq hinv hrq.aged
    have ho_ok := hhs.header_eq
    have hnow_case := hhs.now
    have hlater_case := hhs.later
    have hnever_case := hhs.never
    have header : m.LayerInst.header s rq = ok (o, s) := by
      simp only [m, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header,
        ho_ok, bind_ok]
    refine ⟨o, s, header, ⟨c, e6, hc, q, hrq⟩, header, ?_, ?_, ?_⟩
    · intro hd ho_eq
      obtain ⟨hlen_mtu, hleast0, hbytes_eq, hwrap_spec, hunsent_spec⟩ := hnow_case hd ho_eq
      have hmtu_le : c.mtu.val ≤ 65535 := hinv.cfgOk.mtu_le
      refine ⟨by simp only [RfcFormIpReading.ipMaxPacketLen]; omega, by omega, ?_, ?_⟩
      · intro now out hle_out hsized
        have hout_eq : out.length = hd.len.val + rq.payload.val := by omega
        have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
          simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
        obtain ⟨s', out', e, q', hwrap_ok, hout'_len, hdrop', hstep, hbel, habv, hup, hdwn, htm,
          hnow', _, _, hqr', hinv', hids⟩ := hwrap_spec now (r.clock l now) out hclk hout_eq
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snocAny hstep
          (by intro hr; cases e <;> simp only [Ev.Reconfig] at hr <;> cases habv)
          (by intro hs; cases e <;> simp only [Ev.SetsHost] at hs <;> cases habv) hids
        have hrun' := hrun'C.runs
        have hpad_eq : Machines.Calls.pad hd.least.val out'.val = out'.val :=
          Machines.Calls.pad_of_le (by rw [hleast0]; exact Nat.zero_le _)
        have hkept' := kept_step (xs := [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) hrun' hkept
          (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, hbel])
          (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq, ipWire_eq_wire])
          (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, hup])
          (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hdwn, hpad_eq, ipAddrOf_eq, ipWire_eq_wire])
        have hnow_fin : s'.host.now.val = r.latest (l ++ [e]) := by
          erw [latest_append, latest_singleton_some _ _ _ htm, ← hnow_eq, hnow', hclk]
          omega
        have hat_ev : r.At (r.clock l now) [e] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          erw [htm, Option.some.injEq] at ht'; exact ht'.symm
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') hrun
          (fun k r hm _ => hinv.sound k r hm)
          { runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := by rw [hqr']; exact hinv6, kept := hkept',
            now_eq := hnow_fin } hat_ev
          (Or.inr (now_of_timed hnow_fin hat_ev ⟨e, List.mem_singleton_self _, htm⟩ (latest_le_clock r l now)))
        refine ⟨s', out', es_c, hwrap_ok, hout'_len, hdrop',
          by show (Machines.Calls.pad hd.least.val out'.val).length = hd.requested.bytes.val
             rw [hpad_eq]; show out'.length = hd.requested.bytes.val; rw [hout'_len, hout_eq, hbytes_eq],
          ⟨c, e6, hc, q_c, hrel_c⟩, hat_c, hon_c⟩
      · intro f selected
        have mapped : ∃ g, Machines.Calls.headerRefusal m.LayerInst s hd.len selected f = ok g ∧
            sendRefusalOf g = sendRefusalOf f := by
          cases selected
          · exact ⟨f, rfl, rfl⟩
          · cases f with
            | TooLarge limit =>
              obtain ⟨payloadLimit, effect, _⟩ := prepared_size_refusal_rfc mem s limit hd.len
              exact ⟨.TooLarge payloadLimit, effect, rfl⟩
            | Arguments | NoRoute | LocalNetwork | AddressUnreachable6 => exact ⟨_, rfl, rfl⟩
        obtain ⟨g, forward, sameReason⟩ := mapped
        refine ⟨g, forward, fun now => ?_⟩
        obtain ⟨e, hstep, hbel, habv, hup, hdwn, htm⟩ := hunsent_spec (r.clock l now) f
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by intro hr; cases e <;> simp only [Ev.Reconfig] at hr <;> cases habv)
          (by intro hs; cases e <;> simp only [Ev.SetsHost] at hs <;> cases habv)
          (.still (by cases e <;> first | rfl | cases habv))
        have hrun' := hrun'C.runs
        have hkept' := kept_step (xs := [.above (.request rq), .down (.request hd.requested),
            .unsent f, .up (.never g)]) hrun' hkept
          (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipSendRefusalOf_eq])
          (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq])
          (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hup, ipSendRefusalOf_eq, sameReason])
          (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hdwn, ipAddrOf_eq])
        refine ⟨[e], ⟨c, e6, hc, q, { aged := hrq.aged, runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_ }⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; erw [htm] at ht'; cases ht'),
          onTime_of_runs mem H c e4 e6 g4 g6 s s l _ q q hrun hinv (HostIs.now (by assumption)) hrun' hinv _
              (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; erw [htm] at ht'; cases ht')⟩
        erw [latest_append, latest_singleton_none _ _ htm, ← hnow_eq]; simp
    · intro ho_eq now s' hwant _
      dsimp only [m] at hwant
      obtain ⟨hww_arm, w0, hwake0, hw0_ne⟩ := hlater_case ho_eq now s' hwant
      obtain ⟨s'_w, hwt⟩ := want_spec mem c e4 e6 g4 g6 s q now rq hinv hrq.aged
      have hwant_w := hwt.want_eq
      have hs'_now := hwt.now_eq
      have hinv_s' := hwt.inv
      rw [hwant, Result.ok.injEq] at hwant_w; subst hwant_w
      refine ⟨Or.inl ⟨w0, hwake0, hw0_ne⟩, ?_⟩
      intro s'' hprep_none
      dsimp only [m] at hprep_none
      obtain ⟨q1_p, _, _, _, hp⟩ :=
        ip_prepare_spec_at mem c e4 e6 g4 g6 s' q now hinv_s' hinv6 (hinv_s'.unfinished hrun) hprep_none
      have hinv1_p := hp.inv
      obtain ⟨front, readable, _, _⟩ := front_spec mem s''.host.icmp q1_p.owed hinv1_p.owed
      refine IpEffect.ip_wake_finite_when_armed mem s'' (Or.inl ⟨hinv1_p.routes4Empty, hinv1_p.routes6Empty⟩) ⟨front, readable⟩ (eff := 0) ?_
      have finite := hp.want_arm (by rw [hs'_now]; exact hww_arm)
      have positive : 0 < s''.host.want_wake.val := by
        by_contra! nonpositive
        exact hp.want_ne_zero (UScalar.eq_of_val_eq (Nat.le_zero.mp nonpositive))
      exact Or.inr ⟨finite, positive⟩
    · intro f ho_eq now
      obtain ⟨e, hstep, hbel, habv, hup, hdwn, htm⟩ := hnever_case f ho_eq (r.clock l now)
      obtain ⟨hrun'C, hrun'CH⟩ := hrq.snocAny hstep
        (by intro hr; cases e <;> simp only [Ev.Reconfig] at hr <;> cases habv)
        (by intro hs; cases e <;> simp only [Ev.SetsHost] at hs <;> cases habv) (.still (by cases e <;> first | rfl | cases habv))
      have hrun' := hrun'C.runs
      have hkept' := kept_step (xs := [.above (.request rq), .up (.never f)]) hrun' hkept
        (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, hbel])
        (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq])
        (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
              RfcFormIpReading.ipReading, hup, ipSendRefusalOf_eq])
        (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, hdwn])
      refine ⟨[e], ⟨c, e6, hc, q, { aged := hrq.aged, runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; erw [htm] at ht'; cases ht'),
        onTime_of_runs mem H c e4 e6 g4 g6 s s l _ q q hrun hinv (HostIs.now (by assumption)) hrun' hinv _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; erw [htm] at ht'; cases ht')⟩
      erw [latest_append, latest_singleton_none _ _ htm, ← hnow_eq]; simp
  · -- `want`
    intro s l h now rq hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    obtain ⟨s', hwt⟩ := want_spec mem c e4 e6 g4 g6 s q now rq hinv hrq.aged
    have hwant_ok := hwt.want_eq
    have hnow' := hwt.now_eq
    have hinv' := hwt.inv
    refine ⟨s', [], hwant_ok,
      ⟨c, e6, hc, q,
        { aged := by rw [hnow']; exact hrq.aged
          runs := by rw [IpLayerId4.hostIds_same hwt.ident4_eq hnow']; simpa using hrunC
          host := hHq
          inv := hinv'
          v6_entries := hinv6
          kept := by simpa using hkept
          now_eq := by rw [hnow']; simpa using hnow_eq }⟩,
      (fun _ h => by cases h),
      fun hrec => by simpa using hrec⟩
  · -- `prepare`
    exact fun now hrel => ip_meets_rfc_prepare mem H c₀ e4 g4 g6 now hrel
  · -- `unblocked`
    intro s l h hrel
    exact ⟨_, IpEffect.ip_unblocked_effect mem s, IpRelHosts.with_retry hrel core.num.U64.MAX none⟩
  · -- `wake`
    intro s l h hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    obtain ⟨w, hwk⟩ := wake_spec mem c e4 e6 g4 g6 s q hinv
    have hw_ok := hwk.wake_eq
    refine ⟨w, hw_ok, fun hrec t hnot => ?_⟩
    obtain ⟨hlog, _⟩ := not_overdue_of_recoverable mem H c e4 e6 g4 g6 s l q hrun hinv _ hrec
    -- the log kept its deadlines, so `¬ Recoverable l t` means a reassembly is overdue at `t`
    have hov : q.Overdue t := by
      by_contra hno
      exact hnot (recoverable_of_not_overdue mem H c e4 e6 g4 g6 s l q (HostIs.now (by assumption)) hrun hinv.toIpInv0 hlog t hno)
    obtain ⟨k, r0, hov⟩ := hov.fields
    have hm := hov.mem
    have hlt := hov.past_deadline
    obtain ⟨hle, hlt_max⟩ := earliest_le_first_timeout mem c e4 e6 g4 g6 s q hinv (k, r0) hm
    have hle' : s.reasm.earliest.val ≤ r0.deadline := hle
    have hmax_pos : 0 < U64.max := by simp [U64.max, U64.numBits]
    have hwe := hwk.le_earliest
    exact ⟨fun h => by omega, by omega⟩
  · -- `progress`
    exact ip_progress_aux mem H c₀ e4 g4 g6

end IpLayerTop
