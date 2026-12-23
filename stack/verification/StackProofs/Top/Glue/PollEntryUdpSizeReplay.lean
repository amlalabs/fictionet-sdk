import StackProofs.Top.Glue.PollEntryUdpSizeSpec
import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.PollEntryUdpConfig
import StackProofs.Top.Glue.SocketUdpSizesNotes

/-! Whole-call replay of `UdpSockets.set_sizes`, `set_sizes_loop1`, and
`InterfaceOf.sync_sockets_slow` under dynamic UDP size limits (fixed addresses,
unchanged TCP MTU, arbitrary queued datagrams). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uMem (udp : sockets.UdpMemory UM UE U P Rows Addr) := udp.fictionet_layer_udpmemoryMemoryInst
private abbrev uRows (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

private def unpackUdp (U P : Type)
    (out : Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize × Option Nr × Usize ×
      Std.Array U8 32#usize × U64 × U64 × BootstrapMode UM × Option fictionet_interface_datagrams.TooBig ×
        fictionet_layer_udp.memory.Config) :
    Udp UM U P Rows Addr :=
  { rows := out.1, turn := out.2.1, chosen := out.2.2.1, source4 := out.2.2.2.1,
    source6 := out.2.2.2.2.1, addresses := out.2.2.2.2.2.1, size4_max := out.2.2.2.2.2.2.1,
    size6_max := out.2.2.2.2.2.2.2.1, send_error := out.2.2.2.2.2.2.2.2.1,
    send_error_at := out.2.2.2.2.2.2.2.2.2.1, ephemeral_key := out.2.2.2.2.2.2.2.2.2.2.1,
    ephemeral_binds := out.2.2.2.2.2.2.2.2.2.2.2.1, deferred_at := out.2.2.2.2.2.2.2.2.2.2.2.2.1,
    bootstrap := out.2.2.2.2.2.2.2.2.2.2.2.2.2.1, too_big := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, config :=
    out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

private theorem rowsOkOfLawful {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRows mem)) : RowsOk (uRows mem) :=
  ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨hRows.1, hRows.2.1⟩, hRows.2.2.1, hRows.2.2.2⟩

private theorem refuse_frame {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRows mem)) {u uRef : UdpState} {at_ n : Usize}
    (hcount : (uRows mem).count u.rows = ok n) (href : Udp.refuse mem u at_ = ok uRef) :
    (uRows mem).count uRef.rows = ok n ∧ uRef.size4_max = u.size4_max ∧ uRef.size6_max = u.size6_max ∧
    uRef.source4 = u.source4 ∧ uRef.source6 = u.source6 ∧ uRef.addresses = u.addresses := by
  unfold Udp.refuse at href; obtain ⟨⟨o, back⟩, hrm, href⟩ := Library.bind_ok_inv href
  cases o with
  | none => cases Library.ok_inj href; exact ⟨by rw [hRows.2.2.2 _ _ _ hrm]; exact hcount, rfl, rfl, rfl, rfl, rfl⟩
  | some s =>
    obtain ⟨q, _, href⟩ := Library.bind_ok_inv href; cases Library.ok_inj href
    exact ⟨(hRows.2.1 u.rows at_ s back hrm { s with wait_v6 := .None, tx := q }).1.trans hcount,
      rfl, rfl, rfl, rfl, rfl⟩

private theorem drop_unfit_outcome_frame {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRows mem)) {u u' : UdpState} {n : Usize}
    (hcount : (uRows mem).count u.rows = ok n) (out : DropUnfitOutcome mem u u' n) :
    (uRows mem).count u'.rows = ok n ∧ u'.size4_max = u.size4_max ∧ u'.size6_max = u.size6_max ∧
    u'.source4 = u.source4 ∧ u'.source6 = u.source6 ∧ u'.addresses = u.addresses := by
  cases out with
  | none _ heq => subst heq; exact ⟨hcount, rfl, rfl, rfl, rfl, rfl⟩
  | dropped _ _ _ _ _ _ _ _ _ href _ _ heq =>
    obtain ⟨hc, hs4, hs6, h4, h6, ha⟩ := refuse_frame hRows hcount href; subst heq; exact ⟨hc, hs4, hs6, h4, h6, ha⟩

private theorem queue_failed_v6_frame {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRows mem)) {u u' : UdpState} {n : Usize}
    (hnoErr : u.send_error = none) (hcount : (uRows mem).count u.rows = ok n)
    (hqf : Udp.queue_failed_v6 mem u = ok u') :
    (uRows mem).count u'.rows = ok n ∧ u'.size4_max = u.size4_max ∧ u'.size6_max = u.size6_max ∧
    u'.source4 = u.source4 ∧ u'.source6 = u.source6 ∧ u'.addresses = u.addresses ∧
    (u'.send_error = none ∨ u'.send_error_at ≠ UNFIT) ∧ (u'.send_error = none → u' = u) := by
  unfold Udp.queue_failed_v6 at hqf
  simp only [hnoErr, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hqf
  obtain ⟨cnt, hcnt, hqf⟩ := Library.bind_ok_inv hqf
  obtain ⟨res, hloop, hok⟩ := Library.bind_ok_inv hqf; cases Library.ok_inj hok
  have hcntEq : cnt = n := Library.ok_inj (hcnt.symm.trans hcount); subst cnt
  let Q (w : UdpState) : Prop := (uRows mem).count w.rows = ok n ∧ w.size4_max = u.size4_max ∧
    w.size6_max = u.size6_max ∧ w.source4 = u.source4 ∧ w.source6 = u.source6 ∧ w.addresses = u.addresses ∧
    (w.send_error = none ∨ w.send_error_at ≠ UNFIT) ∧ (w.send_error = none → w = u)
  suffices hmain : ∀ at_ res, Udp.queue_failed_v6_loop mem u.rows u.turn u.chosen u.source4 u.source6
      u.addresses u.size4_max u.size6_max none u.send_error_at u.ephemeral_key u.ephemeral_binds
      u.deferred_at u.bootstrap u.too_big u.config n at_ = ok res → Q (unpackUdp U P res) from
    hmain 0#usize res hloop
  apply Udp.queue_failed_v6_loop.fixpoint_induct mem u.rows u.turn u.chosen u.source4 u.source6
    u.addresses u.size4_max u.size6_max none u.send_error_at u.ephemeral_key u.ephemeral_binds
    u.deferred_at u.bootstrap u.too_big u.config n (motive := fun loop => ∀ at_ res, loop at_ = ok res → Q
    (unpackUdp U P res))
  · exact Loop.answers_admissible1 _
  · intro loop ih at_ res hstep; dsimp only at hstep; split at hstep
    · rename_i hlt; obtain ⟨o2, _, hstep⟩ := Library.bind_ok_inv hstep
      cases o2 with
      | none => obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
      | some s =>
        obtain ⟨b, _, hstep⟩ := Library.bind_ok_inv hstep; split at hstep
        · split at hstep
          · obtain ⟨uRef, href, hstep⟩ := Library.bind_ok_inv hstep; cases Library.ok_inj hstep
            obtain ⟨hc, hs4, hs6, h4, h6, ha⟩ := refuse_frame hRows (u := { u with send_error := none }) hcount href
            have hneUnfit : at_ ≠ UNFIT := by
              intro hEq; unfold UNFIT at hEq; have : at_.val < n.val := hlt; rw [hEq] at this; scalar_tac
            exact ⟨hc, hs4, hs6, h4, h6, ha, Or.inr hneUnfit, fun h0 => by cases h0⟩
          · obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
        · obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
    · cases Library.ok_inj hstep
      have heq : unpackUdp U P (u.rows, u.turn, u.chosen, u.source4, u.source6, u.addresses,
          u.size4_max, u.size6_max, none, u.send_error_at, u.ephemeral_key, u.ephemeral_binds,
          u.deferred_at, u.bootstrap, u.too_big, u.config) = u := by cases u; cases hnoErr; rfl
      dsimp only [Q]; rw [heq]; exact ⟨hcount, rfl, rfl, rfl, rfl, rfl, Or.inl hnoErr, fun _ => rfl⟩

/-! ## Section 1: Purely native whole-call characterization -/

/-- Exact native step-by-step report trace of `UdpSendErrorDrain` / `set_sizes_loop1`,
tracking each `UNFIT` refusal (`DoesNotFit`) and each IP SEND refusal (`IpResult`). -/
inductive SetSizesDrainTrace (mem : memory.Memory UM U P Rows Addr) (now : U64) (n : Usize) :
    UdpState → UdpState → List Ab → Prop where
  | done {u : UdpState} (noErr : u.send_error = none) : SetSizesDrainTrace mem now n u u []
  | unfit {u uMid mid out : UdpState} {why : Nr} {reports : List Ab}
      (someErr : u.send_error = some why) (isUnfit : u.send_error_at = UNFIT)
      (pull : (UdpTakes mem).pull u now = ok (.Up (.Sent (.Refused .DoesNotFit)), mid))
      (hDrop : Udp.drop_unfit mem { u with send_error := none } = ok uMid)
      (hDropOut : DropUnfitOutcome mem { u with send_error := none } uMid n)
      (hQf : Udp.queue_failed_v6 mem uMid = ok mid) (hNoop : uMid.send_error ≠ none → mid = uMid)
      (rest : SetSizesDrainTrace mem now n mid out reports) :
      SetSizesDrainTrace mem now n u out (.Sent (.Refused .DoesNotFit) :: reports)
  | ipRefusal {u mid out : UdpState} {why : Nr} {reports : List Ab}
      (someErr : u.send_error = some why) (notUnfit : u.send_error_at ≠ UNFIT)
      (pull : (UdpTakes mem).pull u now = ok (.Up (.IpResult (some u.send_error_at) (.Refused why)), mid))
      (hQf : Udp.queue_failed_v6 mem { u with send_error := none } = ok mid)
      (rest : SetSizesDrainTrace mem now n mid out reports) :
      SetSizesDrainTrace mem now n u out (.IpResult (some u.send_error_at) (.Refused why) :: reports)

/-- The trace is the drain with its reports. -/
theorem SetSizesDrainTrace.pulls {mem : memory.Memory UM U P Rows Addr} {now : U64} {n : Usize}
    {u out : UdpState} {reports : List Ab} (trace : SetSizesDrainTrace mem now n u out reports) :
    UdpRefusalPulls mem now u reports out := by
  induction trace with
  | done noErr => exact .done noErr
  | unfit someErr _ pull _ _ _ _ _ ih => exact .step someErr pull ih
  | ipRefusal someErr _ pull _ _ ih => exact .step someErr pull ih

/-- Purely native exact trace, field frame, two-phase report order (`k` `DoesNotFit`
refusals followed by `IpResult` refusals), and front-fit postcondition for `UdpSendErrorDrain`. -/
theorem udp_send_error_drain_exact_trace
    (mem : memory.Memory UM U P Rows Addr) (hRows : RowsLawful (uRows mem))
    {u final : UdpState} {now : U64} {n : Usize}
    (hcount : (uRows mem).count u.rows = ok n) (drain : UdpSendErrorDrain mem now u final) :
    ∃ reports,
      SetSizesDrainTrace mem now n u final reports ∧ final.send_error = none ∧
      (uRows mem).count final.rows = ok n ∧
      final.size4_max = u.size4_max ∧ final.size6_max = u.size6_max ∧
      final.source4 = u.source4 ∧ final.source6 = u.source6 ∧ final.addresses = u.addresses ∧
      ∃ k ipReports,
        reports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
        (∀ r ∈ ipReports, ∃ h why, r = .IpResult (some h) (.Refused why)) ∧
        ((u.send_error = none ∨ u.send_error_at ≠ UNFIT) → k = 0) ∧
        (ipReports = [] →
          ((∃ why, u.send_error = some why ∧ u.send_error_at = UNFIT) ∨
            AllFrontsFitBelow mem u.rows u.size4_max u.size6_max n) →
          AllFrontsFitBelow mem final.rows final.size4_max final.size6_max n) := by
  induction drain with
  | @done u noErr =>
    refine ⟨[], .done noErr, noErr, hcount, rfl, rfl, rfl, rfl, rfl, 0, [], rfl,
      (fun _ h => by cases h), (fun _ => rfl), ?_⟩
    intro _ h; rcases h with ⟨_, hSome, _⟩ | hFit
    · rw [noErr] at hSome; cases hSome
    · exact hFit
  | @step u mid out why p someErr hPull rest ih =>
    by_cases hUnfit : u.send_error_at = UNFIT
    · obtain ⟨rfl, uMid, hDrop, hDropOut, hQf, hNoop⟩ := pull_unfit_exact mem someErr hUnfit hcount hPull
      obtain ⟨hCntMid, hS4Mid, hS6Mid, hSrc4Mid, hSrc6Mid, hAddrMid⟩ :=
        drop_unfit_outcome_frame hRows (u := { u with send_error := none }) hcount hDropOut
      have hMidFrame : (uRows mem).count mid.rows = ok n ∧ mid.size4_max = u.size4_max ∧
          mid.size6_max = u.size6_max ∧ mid.source4 = u.source4 ∧ mid.source6 = u.source6 ∧
          mid.addresses = u.addresses := by
        cases hErrMid : uMid.send_error with
        | none =>
          obtain ⟨hc, hs4, hs6, h4, h6, ha, _, _⟩ := queue_failed_v6_frame hRows hErrMid hCntMid hQf
          exact ⟨hc, hs4.trans hS4Mid, hs6.trans hS6Mid, h4.trans hSrc4Mid, h6.trans hSrc6Mid, ha.trans hAddrMid⟩
        | some _ => rw [hNoop (by rw [hErrMid]; simp)]; exact ⟨hCntMid, hS4Mid, hS6Mid, hSrc4Mid, hSrc6Mid, hAddrMid⟩
      obtain ⟨reports, hTr, hOutNone, hOutCnt, hOutS4, hOutS6, hOutSrc4, hOutSrc6, hOutAddr,
        k, ipReports, hRepEq, hIpAll, _, hOutFit⟩ := ih hMidFrame.1
      refine ⟨.Sent (.Refused .DoesNotFit) :: reports,
        .unfit someErr hUnfit hPull hDrop hDropOut hQf hNoop hTr, hOutNone, hOutCnt,
        hOutS4.trans hMidFrame.2.1, hOutS6.trans hMidFrame.2.2.1, hOutSrc4.trans hMidFrame.2.2.2.1,
        hOutSrc6.trans hMidFrame.2.2.2.2.1, hOutAddr.trans hMidFrame.2.2.2.2.2, k + 1, ipReports,
        by rw [hRepEq, List.replicate_succ, List.cons_append], hIpAll, ?_, ?_⟩
      · intro hNot; cases hNot with | inl h0 => rw [someErr] at h0; cases h0 | inr hne => exact (hne hUnfit).elim
      · intro hIpNil _; apply hOutFit hIpNil
        cases hDropOut with
        | none hFit hMidEq =>
          have hMidErr0 : uMid.send_error = none := by rw [hMidEq]
          obtain ⟨_, _, _, _, _, _, hNotUnf, hEqNone⟩ := queue_failed_v6_frame hRows hMidErr0 hCntMid hQf
          cases hErrNext : mid.send_error with
          | none => right; rw [hEqNone hErrNext, hMidEq]; exact hFit
          | some _ =>
            have hNeUnf : mid.send_error_at ≠ UNFIT := hNotUnf.resolve_left (by rw [hErrNext]; simp)
            cases hTr with
            | done h0 => rw [hErrNext] at h0; cases h0
            | unfit _ hU _ _ _ _ _ _ => exact (hNeUnf hU).elim
            | @ipRefusal _ _ _ whyIp _ _ _ _ _ _ =>
              rw [hIpNil, List.append_nil] at hRepEq
              have hMem : ((.IpResult (some mid.send_error_at) (.Refused whyIp)) : Ab) ∈
                  List.replicate k (.Sent (.Refused .DoesNotFit)) := by rw [← hRepEq]; exact List.mem_cons_self
              cases List.eq_of_mem_replicate hMem
        | dropped _ _ _ _ _ lenLim _ _ _ _ _ _ hMidEq =>
          have hMidEq2 : mid = uMid := hNoop (by rw [hMidEq]; simp)
          left; refine ⟨.TooLarge lenLim, ?_, ?_⟩ <;> rw [hMidEq2, hMidEq]
    · have hEff := pull_ip_refusal_effect mem u now someErr hUnfit
      rw [hEff] at hPull; obtain ⟨_, hQf, hok⟩ := Library.bind_ok_inv hPull; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      obtain ⟨hCntMid, hS4Mid, hS6Mid, hSrc4Mid, hSrc6Mid, hAddrMid, hNotUnfMid, _⟩ :=
        queue_failed_v6_frame hRows (u := { u with send_error := none }) rfl hcount hQf
      obtain ⟨reports, hTr, hOutNone, hOutCnt, hOutS4, hOutS6, hOutSrc4, hOutSrc6, hOutAddr,
        k, ipReports, hRepEq, hIpAll, hKZero, _⟩ := ih hCntMid
      have hk0 : k = 0 := hKZero hNotUnfMid; subst hk0; simp only [List.replicate_zero, List.nil_append] at hRepEq
      refine ⟨.IpResult (some u.send_error_at) (.Refused why) :: reports,
        .ipRefusal someErr hUnfit (by rw [hEff, hQf, Std.bind_ok]) hQf hTr, hOutNone, hOutCnt,
        hOutS4.trans hS4Mid, hOutS6.trans hS6Mid, hOutSrc4.trans hSrc4Mid, hOutSrc6.trans hSrc6Mid,
        hOutAddr.trans hAddrMid, 0, .IpResult (some u.send_error_at) (.Refused why) :: ipReports,
        by simp [hRepEq], ?_, (fun _ => rfl), (fun hNil => by cases hNil)⟩
      intro r hr; rcases List.mem_cons.mp hr with rfl | hmem
      · exact ⟨u.send_error_at, why, rfl⟩
      · exact hIpAll r hmem

/-- Purely native exact characterization of `UdpSockets.set_sizes_loop1`. -/
theorem set_sizes_loop1_exact_trace
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (hRows : RowsLawful (uRows (uMem udp)))
    {us : UdpSocks} {now : U64} {n : Usize} {out} (hcount : (uRows (uMem udp)).count us.udp.rows = ok n)
    (run : sockets.udp.UdpSockets.set_sizes_loop1 udp us now = ok out) :
    let u : UdpState := us.udp
    let final : UdpState := (udpSetOf out).udp
    ∃ reports,
      SetSizesDrainTrace (uMem udp) now n u final reports ∧ UdpSendErrorDrain (uMem udp) now u final ∧
      final.send_error = none ∧ final.size4_max = u.size4_max ∧ final.size6_max = u.size6_max ∧
      final.source4 = u.source4 ∧ final.source6 = u.source6 ∧ final.addresses = u.addresses ∧
      ∃ k ipReports,
        reports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
        (∀ r ∈ ipReports, ∃ h why, r = .IpResult (some h) (.Refused why)) ∧
        (ipReports = [] →
          ((∃ why, u.send_error = some why ∧ u.send_error_at = UNFIT) ∨
            AllFrontsFitBelow (uMem udp) u.rows u.size4_max u.size6_max n) →
          AllFrontsFitBelow (uMem udp) final.rows final.size4_max final.size6_max n) := by
  obtain ⟨hdrain, _⟩ := set_sizes_loop1_to_drain udp now us out run
  obtain ⟨reports, hTr, hNone, _, hS4, hS6, hSrc4, hSrc6, hAddr, k, ipR, hEq, hIp, _, hFit⟩ :=
    udp_send_error_drain_exact_trace (uMem udp) hRows hcount hdrain
  exact ⟨reports, hTr, hdrain, hNone, hS4, hS6, hSrc4, hSrc6, hAddr, k, ipR, hEq, hIp, hFit⟩

/-- Purely native whole-call characterization of `UdpSockets.set_sizes`: pre-existing refusal
drain, `Udp.set_sizes` (`DropUnfitOutcome`), post-size two-phase trace, payload limits, and front fit. -/
theorem udp_sockets_set_sizes_native_exact
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (hRows : RowsLawful (uRows (uMem udp)))
    {us us' : UdpSocks} {s4 s6 n : Usize} {now : U64}
    (hcount : (uRows (uMem udp)).count us.udp.rows = ok n)
    (run : sockets.udp.UdpSockets.set_sizes udp us s4 s6 now = ok us') :
    ∃ uPre uSized preReports postReports k ipReports,
      SetSizesDrainTrace (uMem udp) now n us.udp uPre preReports ∧
      UdpSendErrorDrain (uMem udp) now us.udp uPre ∧ uPre.send_error = none ∧
      Udp.set_sizes (uMem udp) uPre s4 s6 = ok uSized ∧
      DropUnfitOutcome (uMem udp) { uPre with size4_max := s4, size6_max := s6 } uSized n ∧
      SetSizesDrainTrace (uMem udp) now n uSized us'.udp postReports ∧
      UdpSendErrorDrain (uMem udp) now uSized us'.udp ∧
      postReports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
      (∀ r ∈ ipReports, ∃ h why, r = .IpResult (some h) (.Refused why)) ∧
      us'.udp.send_error = none ∧ us'.udp.size4_max = s4 ∧ us'.udp.size6_max = s6 ∧
      us'.udp.source4 = us.udp.source4 ∧ us'.udp.source6 = us.udp.source6 ∧ us'.udp.addresses = us.udp.addresses ∧
      (ipReports = [] → AllFrontsFitBelow (uMem udp) us'.udp.rows s4 s6 n) ∧
      sockets.udp.payload_max s4 LENGTH4_MAX = ok us'.payload4_max ∧
      sockets.udp.payload_max s6 LENGTH6_MAX = ok us'.payload6_max ∧
      UdpSetAfter udp { us with payload4_max := us'.payload4_max, payload6_max := us'.payload6_max } us'
        us'.udp (preReports ++ postReports) ∧
      us'.set = us.set ∧ us'.count = us.count ∧
      us'.queue_entries = us.queue_entries ∧ us'.queue_bytes = us.queue_bytes := by
  obtain ⟨uPreN, uSizedN, preN, postN, prePulls, sizedN, postPulls, hp4, hp6, noted⟩ := set_sizes_noted run
  unfold sockets.udp.UdpSockets.set_sizes at run
  obtain ⟨out0, hloop0, run⟩ := Library.bind_ok_inv run; obtain ⟨uSized, hset, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨out1, hloop1, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
  obtain ⟨hpre, hpreNone, _, _, _, _, _⟩ := set_sizes_loop0_to_drain udp now us out0 hloop0
  obtain ⟨preRep, hPreTr, _, hPreCnt, _, _, hPreSrc4, hPreSrc6, hPreAddr, _⟩ :=
    udp_send_error_drain_exact_trace (uMem udp) hRows hcount hpre
  let uPre : UdpState :=
    { rows := out0.2.1, turn := out0.2.2.1, chosen := out0.2.2.2.1, source4 := out0.2.2.2.2.1,
      source6 := out0.2.2.2.2.2.1, addresses := out0.2.2.2.2.2.2.1, size4_max := out0.2.2.2.2.2.2.2.1,
      size6_max := out0.2.2.2.2.2.2.2.2.1, send_error := out0.2.2.2.2.2.2.2.2.2.1, send_error_at := out0.2.2.2.2.2.2.2.2.2.2.1,
      ephemeral_key := out0.2.2.2.2.2.2.2.2.2.2.2.1, ephemeral_binds := out0.2.2.2.2.2.2.2.2.2.2.2.2.1,
      deferred_at := out0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, bootstrap := out0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      too_big := out0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        config := out0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
  have hDrop := (set_sizes_exact (uMem udp) hPreCnt hset).1 hpreNone
  obtain ⟨hSizedCnt, hSizedS4, hSizedS6, hSizedSrc4, hSizedSrc6, hSizedAddr⟩ :=
    drop_unfit_outcome_frame hRows (u := { uPre with size4_max := s4, size6_max := s6 }) hPreCnt hDrop
  obtain ⟨postRep, hPostTr, hPostDrain, hPostNone, hPostS4, hPostS6, hPostSrc4, hPostSrc6, hPostAddr,
    k, ipR, hPostEq, hIpAll, hPostFit⟩ := set_sizes_loop1_exact_trace udp hRows hSizedCnt hloop1
  refine ⟨uPre, uSized, preRep, postRep, k, ipR, hPreTr, hpre, hpreNone, hset, hDrop, hPostTr, hPostDrain,
    hPostEq, hIpAll, hPostNone, hPostS4.trans hSizedS4, hPostS6.trans hSizedS6,
    (hPostSrc4.trans hSizedSrc4).trans hPreSrc4, (hPostSrc6.trans hSizedSrc6).trans hPreSrc6,
    (hPostAddr.trans hSizedAddr).trans hPreAddr, ?_, hp4, hp6, ?_, noted.set_eq, noted.count_eq,
    noted.queue_entries_eq, noted.queue_bytes_eq⟩
  rotate_left
  · obtain ⟨rfl, rfl⟩ := prePulls.unique hPreTr.pulls
    cases Library.ok_inj (hset.symm.trans sizedN)
    obtain ⟨rfl, _⟩ := postPulls.unique hPostTr.pulls
    exact noted
  intro hIpNil
  have hFitPost := hPostFit hIpNil (by
    cases hDrop with
    | none hAll hEq => right; rw [hEq]; exact hAll
    | dropped _ _ _ _ _ lenLim _ _ _ _ _ _ hEq => left; refine ⟨.TooLarge lenLim, ?_, ?_⟩ <;> rw [hEq])
  change AllFrontsFitBelow (uMem udp) (udpSetOf out1).udp.rows
    (udpSetOf out1).udp.size4_max (udpSetOf out1).udp.size6_max n at hFitPost
  rw [hPostS4, hSizedS4, hPostS6, hSizedS6] at hFitPost; exact hFitPost

/-! ## Section 2: Dynamic-sizes RFC drain induction -/

/-- Existential dynamic-sizes UDP invariant matching `LayerSyncStep`'s `(S → H → Prop)` shape. -/
def UdpDynamicSizeInv (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : UdpState) (h : List UdpPullHistoryItem) : Prop := ∃ l q tagged, UdpSizeStateRel mem c₀ facts₀ n s l h q tagged

/-- `.normal`-mode dynamic-sizes UDP invariant (`send_error = none ∨ send_error_at ≠ UNFIT`). -/
def UdpDynamicNormalInv (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : UdpState) (h : List UdpPullHistoryItem) : Prop :=
  ∃ l q tagged, UdpSizeStateRel mem c₀ facts₀ n s l h q tagged ∧ (s.send_error = none ∨ s.send_error_at ≠ UNFIT)

/-- Boundary history items appended by a sequence of addressed `UdpPullCall.inr ()` reports. -/
def pullHistoryOfReports (reports : List Ab) : List UdpPullHistoryItem :=
  reports.flatMap (fun r => [.above (.call (.inr ())), .up (.answer (.inr (.Up r)))])

/-- Lift any `UdpSendErrorDrain` (`set_sizes_loop0` or `set_sizes_loop1`) across `UdpSizeStateRel`,
establishing `.normal` mode (`final.send_error = none`), `ReportSlotSound`, and exact report history. -/
theorem udp_send_error_drain_preserves_size_rel
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u final : UdpState} {now : U64} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRows mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : UdpSizeStateRel mem c₀ facts₀ n u l h q tagged) (drain : UdpSendErrorDrain mem now u final) :
    ∃ es q' tagged' reports,
      UdpSizeStateRel mem c₀ facts₀ n final (l ++ es) (h ++ pullHistoryOfReports reports) q' tagged' ∧
      final.send_error = none ∧ q'.appliedSizes = q.appliedSizes ∧
      (u.send_error = none → final = u ∧ es = [] ∧ q' = q ∧ tagged' = tagged ∧ reports = []) ∧
      (u.send_error ≠ none → q'.res.ReportSlotSound) ∧
      ∃ k ipReports,
        reports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
        (∀ r ∈ ipReports, ∃ hd why, r = .IpResult (some hd) (.Refused why)) ∧
        ((u.send_error = none ∨ u.send_error_at ≠ UNFIT) → k = 0) ∧
        (u.send_error ≠ none → u.send_error_at ≠ UNFIT → ipReports ≠ []) ∧
        (ipReports = [] → (∃ why, u.send_error = some why ∧ u.send_error_at = UNFIT) →
          AllFrontsFitBelow mem final.rows final.size4_max final.size6_max n) := by
  have rows := rowsOkOfLawful hRows
  induction drain generalizing l h q tagged with
  | @done u noErr =>
    refine ⟨[], q, tagged, [], by simpa [pullHistoryOfReports] using rel, noErr, rfl,
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩), (fun hne => (hne noErr).elim), 0, [], rfl,
      (fun _ hm => by cases hm), (fun _ => rfl), (fun hne _ => (hne noErr).elim), ?_⟩
    intro _ ⟨_, hSome, _⟩; rw [noErr] at hSome; cases hSome
  | @step u mid out why p someErr hPull rest ih =>
    by_cases hUnfit : u.send_error_at = UNFIT
    · obtain ⟨hp, es1, q1, tagged1, rel1, hSz1, _, hSlot1⟩ :=
        rel.pull_unfit_step rows hSendFacts someErr hUnfit hPull; subst hp
      obtain ⟨es2, q2, tagged2, reports, rel2, hOutNone, hSz2, hIdle2, hSlot2,
        k, ipR, hRepEq, hIpAll, _, hIpNonEmpty2, hFit2⟩ := ih rel1
      refine ⟨es1 ++ es2, q2, tagged2, .Sent (.Refused .DoesNotFit) :: reports,
        by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using rel2,
        hOutNone, hSz2.trans hSz1, (fun h0 => by rw [someErr] at h0; cases h0), ?_,
        k + 1, ipR, by rw [hRepEq, List.replicate_succ, List.cons_append], hIpAll, ?_,
        (fun _ hne => (hne hUnfit).elim), ?_⟩
      · intro _; cases hMidErr : mid.send_error with
        | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdle2 hMidErr; rw [hQEq]; exact (hSlot1 hMidErr).1
        | some _ => exact hSlot2 (by rw [hMidErr]; simp)
      · intro hNot; cases hNot with | inl h0 => rw [someErr] at h0; cases h0 | inr hne => exact (hne hUnfit).elim
      · intro hIpNil _; cases hMidErr : mid.send_error with
        | none => obtain ⟨hOutEq, _, _, _, _⟩ := hIdle2 hMidErr; rw [hOutEq]; exact (hSlot1 hMidErr).2
        | some whyMid =>
          by_cases hMidUnf : mid.send_error_at = UNFIT
          · exact hFit2 hIpNil ⟨whyMid, hMidErr, hMidUnf⟩
          · exact (hIpNonEmpty2 (by rw [hMidErr]; simp) hMidUnf hIpNil).elim
    · obtain ⟨hp, es1, q1, tagged1, rel1, hSz1, _, hSlot1⟩ :=
        rel.pull_ip_refusal_step rows someErr hUnfit hPull; subst hp
      obtain ⟨es2, q2, tagged2, reports, rel2, hOutNone, hSz2, hIdle2, hSlot2,
        k, ipR, hRepEq, hIpAll, hKZero, _, _⟩ := ih rel1
      have hNotUnf1 : mid.send_error = none ∨ mid.send_error_at ≠ UNFIT := by
        cases rel1.mode with
        | normal hN _ => exact hN
        | unfit _ _ _ _ _ _ _ =>
          have hEff := pull_ip_refusal_effect mem u now someErr hUnfit; rw [hEff] at hPull
          obtain ⟨_, hQf, hok⟩ := Library.bind_ok_inv hPull; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
          exact (queue_failed_v6_frame hRows (u := { u with send_error := none }) rfl rel.count_eq hQf).2.2.2.2.2.2.1
      have hk0 : k = 0 := hKZero hNotUnf1; subst hk0; simp only [List.replicate_zero, List.nil_append] at hRepEq
      refine ⟨es1 ++ es2, q2, tagged2, .IpResult (some u.send_error_at) (.Refused why) :: reports,
        by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using rel2,
        hOutNone, hSz2.trans hSz1, (fun h0 => by rw [someErr] at h0; cases h0), ?_,
        0, .IpResult (some u.send_error_at) (.Refused why) :: ipR, by simp [hRepEq], ?_,
        (fun _ => rfl), (fun _ _ hNil => by cases hNil), (fun hNil => by cases hNil)⟩
      · intro _; cases hMidErr : mid.send_error with
        | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdle2 hMidErr; rw [hQEq]; exact hSlot1 hMidErr
        | some _ => exact hSlot2 (by rw [hMidErr]; simp)
      · intro r hr; rcases List.mem_cons.mp hr with rfl | hmem
        · exact ⟨u.send_error_at, why, rfl⟩
        · exact hIpAll r hmem

/-- Dynamic-sizes RFC lift of `UdpSockets.set_sizes_loop1`. -/
theorem set_sizes_loop1_preserves_size_rel
    (udp : sockets.UdpMemory UM UE U P Rows Addr) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us : UdpSocks} {now : U64} {out} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRows (uMem udp))) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : UdpSizeStateRel (uMem udp) c₀ facts₀ n us.udp l h q tagged)
    (run : sockets.udp.UdpSockets.set_sizes_loop1 udp us now = ok out) :
    let u : UdpState := us.udp
    let final : UdpState := (udpSetOf out).udp
    ∃ es q' tagged' reports,
      UdpSizeStateRel (uMem udp) c₀ facts₀ n final (l ++ es) (h ++ pullHistoryOfReports reports) q' tagged' ∧
      final.send_error = none ∧ q'.appliedSizes = q.appliedSizes ∧
      (u.send_error = none → final = u ∧ es = [] ∧ q' = q ∧ tagged' = tagged ∧ reports = []) ∧
      (u.send_error ≠ none → q'.res.ReportSlotSound) ∧
      ∃ k ipReports,
        reports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
        (∀ r ∈ ipReports, ∃ hd why, r = .IpResult (some hd) (.Refused why)) ∧
        (ipReports = [] → (∃ why, u.send_error = some why ∧ u.send_error_at = UNFIT) →
          AllFrontsFitBelow (uMem udp) final.rows final.size4_max final.size6_max n) := by
  obtain ⟨hdrain, _⟩ := set_sizes_loop1_to_drain udp now us out run
  obtain ⟨es, q', tagged', rep, rel', hNone, hSz, hIdle, hSlot, k, ipR, hEq, hIp, _, _, hFit⟩ :=
    udp_send_error_drain_preserves_size_rel hRows hSendFacts rel hdrain
  exact ⟨es, q', tagged', rep, rel', hNone, hSz, hIdle, hSlot, k, ipR, hEq, hIp, hFit⟩

/-- Compose `Udp.set_sizes` with `set_sizes_loop1_preserves_size_rel` from `.normal` mode (`uPre.send_error = none`). -/
theorem udp_set_sizes_and_drain_preserves_size_rel
    (udp : sockets.UdpMemory UM UE U P Rows Addr) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n s4 s6 : Usize}
    {uPre : UdpState} {sized : UdpSocks} {now : U64} {out} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRows (uMem udp))) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : UdpSizeStateRel (uMem udp) c₀ facts₀ n uPre l h q tagged)
    (hNoErr : uPre.send_error = none) (hSlotPre : q.res.ReportSlotSound)
    (hset : Udp.set_sizes (uMem udp) uPre s4 s6 = ok sized.udp)
    (hloop : sockets.udp.UdpSockets.set_sizes_loop1 udp sized now = ok out) :
    let final : UdpState := (udpSetOf out).udp
    ∃ es q' tagged' reports,
      UdpSizeStateRel (uMem udp) c₀ facts₀ n final
        (l ++ .setSizes s4 s6 :: es) (h ++ pullHistoryOfReports reports) q' tagged' ∧
      final.send_error = none ∧ q'.appliedSizes = some (s4, s6) ∧ q'.res.ReportSlotSound ∧
      ∃ k ipReports,
        reports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
        (∀ r ∈ ipReports, ∃ hd why, r = .IpResult (some hd) (.Refused why)) ∧
        (ipReports = [] → AllFrontsFitBelow (uMem udp) final.rows s4 s6 n) := by
  obtain ⟨rel1, _⟩ := rel.set_sizes_step s4 s6 (rowsOkOfLawful hRows) (Or.inl hNoErr) hset
  obtain ⟨es, q', tagged', rep, rel2, hOutNone, hSzEq, hIdle2, hSlot2, k, ipR, hRepEq, hIpAll, hFit2⟩ :=
    set_sizes_loop1_preserves_size_rel udp hRows hSendFacts rel1 hloop
  refine ⟨es, q', tagged', rep, by simpa only [List.append_assoc, List.singleton_append] using rel2,
    hOutNone, hSzEq, ?_, k, ipR, hRepEq, hIpAll, ?_⟩
  · cases hSizedErr : sized.udp.send_error with
    | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdle2 hSizedErr; rw [hQEq]; exact hSlotPre
    | some _ => exact hSlot2 (by rw [hSizedErr]; simp)
  · intro hIpNil
    obtain ⟨_, _, _, _, hS4, hS6, _, _, _, _, _, _, _, _⟩ :=
      set_sizes_loop1_exact_trace udp hRows rel1.count_eq hloop
    have hDrop := (set_sizes_exact (uMem udp) rel.count_eq hset).1 hNoErr
    obtain ⟨_, hSizedS4, hSizedS6, _, _, _⟩ :=
      drop_unfit_outcome_frame hRows (u := { uPre with size4_max := s4, size6_max := s6 }) rel.count_eq hDrop
    cases hDrop with
    | none hAll hEq => obtain ⟨hFinEq, _, _, _, _⟩ := hIdle2 (by rw [hEq, hNoErr]); rw [hFinEq, hEq]; exact hAll
    | dropped _ _ _ _ _ lenLim _ _ _ _ _ _ hEq =>
      have hFit := hFit2 hIpNil ⟨.TooLarge lenLim, by rw [hEq], by rw [hEq]⟩
      change AllFrontsFitBelow (uMem udp) (udpSetOf out).udp.rows
        (udpSetOf out).udp.size4_max (udpSetOf out).udp.size6_max n at hFit
      rw [hS4, hSizedS4, hS6, hSizedS6] at hFit; exact hFit

/-- Full whole-call dynamic-sizes RFC lift of `UdpSockets.set_sizes` from any pre-sync
`UdpReportPullRel`, preserving pre-sync log history under `facts₀`. -/
theorem udp_sockets_set_sizes_preserves_size_rel
    (udp : sockets.UdpMemory UM UE U P Rows Addr) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n s4 s6 : Usize}
    {us us' : UdpSocks} {now : U64} {l : List UdpPullEvent} {h : List UdpPullHistoryItem}
    (hRows : RowsLawful (uRows (uMem udp))) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : UdpReportPullRel (uMem udp) c₀ facts₀ n us.udp l h)
    (run : sockets.udp.UdpSockets.set_sizes udp us s4 s6 now = ok us') :
    ∃ es q' tagged' preReports postReports,
      UdpSizeStateRel (uMem udp) c₀ facts₀ n us'.udp (l.map UdpSizeEvent.pull ++ es)
        (h ++ pullHistoryOfReports (preReports ++ postReports)) q' tagged' ∧
      us'.udp.send_error = none ∧ q'.appliedSizes = some (s4, s6) ∧ q'.res.ReportSlotSound ∧
      ∃ k ipReports,
        postReports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
        (∀ r ∈ ipReports, ∃ hd why, r = .IpResult (some hd) (.Refused why)) ∧
        (ipReports = [] → AllFrontsFitBelow (uMem udp) us'.udp.rows s4 s6 n) := by
  obtain ⟨q0, tagged0, rel0, hSlot0⟩ := UdpSizeStateRel.of_udpReportPullRel rel
  unfold sockets.udp.UdpSockets.set_sizes at run
  obtain ⟨out0, hloop0, run⟩ := Library.bind_ok_inv run; obtain ⟨uSized, hset, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨out1, hloop1, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
  obtain ⟨hpre, hpreNone, _, _, _, _, _⟩ := set_sizes_loop0_to_drain udp now us out0 hloop0
  obtain ⟨esPre, qPre, taggedPre, preRep, relPre, _, _, hIdlePre, hSlotPreFn, _⟩ :=
    udp_send_error_drain_preserves_size_rel hRows hSendFacts rel0 hpre
  have hSlotPre : qPre.res.ReportSlotSound := by
    cases hErr0 : us.udp.send_error with
    | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdlePre hErr0; rw [hQEq]; exact hSlot0
    | some _ => exact hSlotPreFn (by rw [hErr0]; simp)
  obtain ⟨esPost, qPost, taggedPost, postRep, relPost, hPostNone, hPostSz, hSlotPost,
    k, ipR, hPostEq, hIpAll, hFit⟩ :=
    udp_set_sizes_and_drain_preserves_size_rel udp hRows hSendFacts relPre hpreNone hSlotPre hset hloop1
  refine ⟨esPre ++ .setSizes s4 s6 :: esPost, qPost, taggedPost, preRep, postRep,
    by simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc] using relPost,
    hPostNone, hPostSz, hSlotPost, k, ipR, hPostEq, hIpAll, hFit⟩

/-! ## Section 3: `LayerSyncStep` `setSizes` branch and `PollEntrySocketSyncReplay` integration -/

/-- Replaces the `setSizes` branch of `LayerSyncStep (runUdpSyncCall mem)` under
`UdpDynamicNormalInv` → `UdpDynamicSizeInv` for arbitrary queued datagrams. -/
theorem udpDynamicSizeInv_setSizes_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hRows : RowsLawful (uRows mem)) {s s' : UdpState} {h : List UdpPullHistoryItem} {z4 z6 : Usize}
    (inv : UdpDynamicNormalInv mem c₀ facts₀ n s h)
    (run : runUdpSyncCall mem s (.setSizes z4 z6) = ok s') :
    UdpDynamicSizeInv mem c₀ facts₀ n s' h := by
  obtain ⟨l, q, tagged, rel, hNotUnfit⟩ := inv
  obtain ⟨rel', _⟩ := rel.set_sizes_step z4 z6 (rowsOkOfLawful hRows) hNotUnfit run
  exact ⟨l ++ [.setSizes z4 z6], { q with appliedSizes := some (z4, z6) }, tagged, rel'⟩

private theorem check_sources_loop_keeps_normal_body
    {mem : memory.Memory UM U P Rows Addr}
    (hM : UdpLayerRfc.Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRowsLaw : RowsLawful (uRows mem)) (hRows : RowsOk (uRows mem))
    {c : Cfg} {n : Usize} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {tagged : List (Usize × Udp.Host.PendingSend)} (base : UdpState) :
    ∀ t i out, Udp.check_sources_loop mem t c.s4 c.s6 base.addresses n i = ok out →
      UdpSizeNormalBody mem c { base with rows := t } q ups n tagged →
      UdpSizeNormalBody mem c { base with rows := out } q ups n tagged := by
  apply Udp.check_sources_loop.fixpoint_induct mem c.s4 c.s6 base.addresses n
    (motive := fun loop => ∀ t i out, loop t i = ok out →
      UdpSizeNormalBody mem c { base with rows := t } q ups n tagged →
      UdpSizeNormalBody mem c { base with rows := out } q ups n tagged)
  · exact Loop.answers_admissible2 _
  · intro loop ih t i out run b; dsimp only at run; split at run
    · rename_i hlt; obtain ⟨⟨o, back⟩, hrm, run⟩ := Library.bind_ok_inv run
      obtain ⟨t2, hupd, run⟩ := Library.bind_ok_inv run; obtain ⟨i1, _, run⟩ := Library.bind_ok_inv run
      apply ih t2 i1 out run
      cases o with
      | none => cases Library.ok_inj hupd; rw [hRows.none_back t i back hrm]; exact b
      | some sock =>
        obtain ⟨sock', hck, hupd⟩ := Library.bind_ok_inv hupd; cases Library.ok_inj hupd
        obtain ⟨g, hgEq, rowView⟩ := b.row_witness; obtain ⟨_, _, hread, hmut⟩ := hRowsLaw.1 t i
        cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
        obtain ⟨sockSim, hckSim, hsim', hwait', hrows'⟩ :=
          UdpLayerSim.sim_check_source_from_rows mem hM hRows b.sim rowView hlt hread hrm
        have hsockEq : sock' = sockSim := Library.ok_inj (hck.symm.trans hckSim); subst hsockEq
        have hlenEq : sock'.tx.len = sock.tx.len := PrefixUdp.checked_source_keeps_tx (mem := mem) hck
        have hwrite := (hRows.law.write t i sock back hrm sock').rows
        refine ⟨hsim', b.agrees, b.queueMap, ?_, (fun j sj hj hrowj => by rw [← hgEq j]; exact hrows'.1 j sj hj hrowj),
          b.tailsReady, ?_, ?_⟩
        · intro j sj hj hrowj hne; change (uRows mem).row (back (some sock')) j = ok (some sj) at hrowj
          rw [hwrite] at hrowj; by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj
            rw [hwait']; exact b.heads j sock hj hread (by rwa [← hlenEq])
          · rw [ite_eq_right e] at hrowj; exact b.heads j sj hj hrowj hne
        · intro entry hmem; obtain ⟨hltE, sk, hsk⟩ := b.tagPresent entry hmem; refine ⟨hltE, ?_⟩
          by_cases e : entry.1 = i
          · exact ⟨sock', by change (uRows mem).row (back (some sock')) entry.1 = _; rw [hwrite, ite_eq_left e]⟩
          · exact ⟨sk, by change (uRows mem).row (back (some sock')) entry.1 = _; rw [hwrite, ite_eq_right e]; exact hsk⟩
        · intro j sj hj hrowj hzero; change (uRows mem).row (back (some sock')) j = ok (some sj) at hrowj
          rw [hwrite] at hrowj; by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj
            rw [hwait']; exact b.emptyReady j sock hj hread (hlenEq.symm.trans hzero)
          · rw [ite_eq_right e] at hrowj; exact b.emptyReady j sj hj hrowj hzero
    · cases Library.ok_inj run; exact b

private theorem source4_of_cfg_ok_replay {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {ad : Addr} (reads : UdpEffect.ReadsAs mem.AddressListInst ad c.addrs) (okCfg : CfgOk c) :
    fictionet_layer_udp.source4_of mem.AddressListInst c.s4 ad = ok c.s4 := by
  rw [UdpEffect.source4_of_eq reads c.s4]; unfold UdpEffect.source4Of
  by_cases nz : c.s4 = 0#u32
  · have hcond : (c.s4 != 0#u32) = false := by simp [nz]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnone : c.addrs.v4.val.find? UdpEffect.source4Test = none := by
      rw [List.find?_eq_none]; intro x hx; have hx0 := (okCfg.addrs4 x hx).2 nz; simp [UdpEffect.source4Test, hx0]
    rw [hnone, nz]; rfl
  · simp [bne_iff_ne.mpr nz]

/-- Under fixed addresses/sources, `Udp.check_sources` preserves `.normal` `UdpSizeStateRel`
(for arbitrary queued datagrams and any applied size limits). -/
theorem udp_size_state_rel_check_sources
    {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRows mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpSizeStateRel mem c₀ facts₀ n s l h q tagged)
    (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (run : Udp.check_sources mem s = ok s') :
    UdpSizeStateRel mem c₀ facts₀ n s' l h q tagged ∧ (s'.send_error = none ∨ s'.send_error_at ≠ UNFIT) := by
  have body : UdpSizeNormalBody mem (cfgWithSizes c₀ q.appliedSizes) s q.res (ups (projectUdpHistory h)) n tagged := by
    cases rel.mode with
    | normal _ b => exact b
    | unfit _ err atU _ _ _ _ =>
      cases notUnfit with | inl h0 => rw [err] at h0; cases h0 | inr hne => exact (hne atU).elim
  unfold Udp.check_sources at run
  obtain ⟨s4', hs4', run⟩ := Library.bind_ok_inv run; obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, hloop, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
  have hs4eq : s4' = (cfgWithSizes c₀ q.appliedSizes).s4 := by
    rw [body.sim.config.source4] at hs4'
    exact Library.ok_inj (hs4'.symm.trans (source4_of_cfg_ok_replay body.sim.config.addresses body.sim.config.cfg_ok))
  have hcntEq : cnt = n := Library.ok_inj (hcnt.symm.trans body.sim.count)
  subst s4'; subst cnt; rw [body.sim.config.source6] at hloop
  have body' := check_sources_loop_keeps_normal_body (UdpLayerRfc.Lawful.of_chain hM) hRows (rowsOkOfLawful hRows) s s.rows 0#usize out hloop body
  have huEq : ({ s with rows := out, source4 := (cfgWithSizes c₀ q.appliedSizes).s4 } : UdpState) = { s with rows := out } := by
    have h4 := body.sim.config.source4; cases s; dsimp only at h4; rw [← h4]
  rw [huEq]; exact ⟨⟨rel.run, rel.kept, .normal notUnfit body'⟩, notUnfit⟩

/-- Joined-layer `openPollSocketSyncApi` replay of `UdpSockets.set_sizes` paired with
`udp_sockets_set_sizes_preserves_size_rel` and `PrefixUdp.sizes`. -/
theorem udp_set_sizes_and_drain_reaches_joined
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {initial joined : Layers} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n s4 s6 : Usize} {now : U64} {us us' : UdpSocks}
    {l : List UdpPullEvent} {h : List UdpPullHistoryItem}
    (hRows : RowsLawful (uRows (uMem udp))) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (prior : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined)
    (hUdpEq : joined.upper.second = us.udp)
    (rel : UdpReportPullRel (uMem udp) c₀ facts₀ n us.udp l h)
    (ready : PrefixUdp (uMem udp) us.count us.udp)
    (run : sockets.udp.UdpSockets.set_sizes udp us s4 s6 now = ok us') :
    PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial
      { joined with upper := { joined.upper with second := us'.udp } } ∧
    PrefixUdp (uMem udp) us'.count us'.udp ∧
    ∃ es q' tagged' preReports postReports,
      UdpSizeStateRel (uMem udp) c₀ facts₀ n us'.udp (l.map UdpSizeEvent.pull ++ es)
        (h ++ pullHistoryOfReports (preReports ++ postReports)) q' tagged' ∧
      us'.udp.send_error = none ∧ q'.appliedSizes = some (s4, s6) ∧ q'.res.ReportSlotSound := by
  have hCount : (uRows (uMem udp)).count us.udp.rows = ok n := by
    obtain ⟨_, _, rel0, _⟩ := UdpSizeStateRel.of_udpReportPullRel rel; exact rel0.count_eq
  obtain ⟨uPre, uSized, _, _, _, _, _, hpre, _, hset, _, _, hpost, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    udp_sockets_set_sizes_native_exact udp hRows hCount run
  obtain ⟨es, q', tagged', preR, postR, rel', hNone, hSz, hSlot, _⟩ :=
    udp_sockets_set_sizes_preserves_size_rel udp hRows hSendFacts rel run
  let j1 : Layers := { joined with upper := { joined.upper with second := uPre } }
  let j2 : Layers := { j1 with upper := { j1.upper with second := uSized } }
  let tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu
  have r1 : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j1 :=
    prior.append ((udp_error_drain_reaches_joined (tcpApi := tcpApi) (joined := joined) (hUdpEq ▸ hpre)).withScheduleCalls.withSocketSyncCalls)
  have r2 : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j2 :=
    r1.append (udp_set_sizes_reaches_joined (joined := j1) now hset)
  have r3 : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial { joined with upper := { joined.upper with second := us'.udp } } :=
    r2.append ((udp_error_drain_reaches_joined (tcpApi := tcpApi) (joined := j2) hpost).withScheduleCalls.withSocketSyncCalls)
  obtain ⟨hReady', hCnt', _, _, _⟩ := PrefixUdp.sizes hRows ready run
  exact ⟨r3, by rw [hCnt']; exact hReady', es, q', tagged', preR, postR, rel', hNone, hSz, hSlot⟩

/-- Whole-call replay of `InterfaceOf.sync_sockets_slow` under fixed addresses and unchanged
TCP MTU (arbitrary queued UDP datagrams): joined `PollReach`, `PrefixLive.sync`, exact
two-phase report trace, and post-`check_sources` `.normal` `UdpSizeStateRel`. -/
theorem sync_sockets_slow_udp_size_change_replay
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {initial joined : Layers} {s : iface.InterfaceOf R MB}
    {ss ss' : Socks} {control : Control} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List UdpPullEvent} {h : List UdpPullHistoryItem}
    (hM : SliceLawful (uMem udp).coreconvertAsRefSelf_MetaSliceMetaInst (uMem udp).coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRows (uMem udp))) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (prior : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined)
    (related : Related s ss control joined)
    (live : PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial) s ss control joined)
    (rel : UdpReportPullRel (uMem udp) c₀ facts₀ n ss.udp.udp l h)
    (sameSrc4 : s.stack.sources.1 = ss.udp.udp.source4) (sameSrc6 : s.stack.sources.2 = ss.udp.udp.source6)
    (sameAddrs : udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok ss.udp.udp.addresses)
    (sameMtu : s.cx.device_ip_mtu = ss.tcp.host.device_mtu)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let j' := joinedView s ss' control
    PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j' ∧
    PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial) s ss' control j' ∧
    ∃ uChecked es q' tagged' preReports postReports k ipReports,
      UdpSizeStateRel (uMem udp) c₀ facts₀ n uChecked (l.map UdpSizeEvent.pull ++ es)
        (h ++ pullHistoryOfReports (preReports ++ postReports)) q' tagged' ∧
      uChecked.send_error = none ∧ q'.appliedSizes = some s.stack.sizes ∧ q'.res.ReportSlotSound ∧
      postReports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
      (∀ r ∈ ipReports, ∃ hd why, r = .IpResult (some hd) (.Refused why)) ∧
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst (uMem udp)).LayerInst.unblocked
        ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, uChecked, fictionet_layer_udp.PROTOCOL,
          s.stack.turn, control.holder⟩ =
        ok ⟨ss'.tcp.host, fictionet_layer_tcp.PROTOCOL, ss'.udp.udp, fictionet_layer_udp.PROTOCOL,
          s.stack.turn, control.holder⟩ := by
  have ⟨hReach', _, _, _, _, hLive'⟩ := sync_sockets_slow_prefix_step hRows prior related live run
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu,
    haddr, hpre, hpreNone, hset, hpost, hpostNone, hchk, hmtu, hunb⟩ := sync_sockets_slow_factor run
  have hStartEq :
      ({ ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' } : UdpState) =
      ss.udp.udp := by rw [sameSrc4, sameSrc6, Library.ok_inj (haddr.symm.trans sameAddrs)]
  rw [hStartEq] at hpre; obtain ⟨q0, tagged0, rel0, hSlot0⟩ := UdpSizeStateRel.of_udpReportPullRel rel
  obtain ⟨esPre, qPre, taggedPre, preRep, relPre, _, _, hIdlePre, hSlotPreFn, _⟩ :=
    udp_send_error_drain_preserves_size_rel hRows hSendFacts rel0 hpre
  have hSlotPre : qPre.res.ReportSlotSound := by
    cases hErr0 : ss.udp.udp.send_error with
    | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdlePre hErr0; rw [hQEq]; exact hSlot0
    | some _ => exact hSlotPreFn (by rw [hErr0]; simp)
  obtain ⟨relSized, _⟩ := relPre.set_sizes_step s.stack.sizes.1 s.stack.sizes.2 (rowsOkOfLawful hRows) (Or.inl hpreNone) hset
  obtain ⟨esPost, qDrained, taggedDrained, postRep, relDrained, _, hSzDrained, hIdlePost, hSlotDrainedFn,
    k, ipR, hPostEq, hIpAll, _⟩ := udp_send_error_drain_preserves_size_rel hRows hSendFacts relSized hpost
  have hSlotDrained : qDrained.res.ReportSlotSound := by
    cases hErrS : uSized.send_error with
    | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdlePost hErrS; rw [hQEq]; exact hSlotPre
    | some _ => exact hSlotDrainedFn (by rw [hErrS]; simp)
  obtain ⟨relChecked, _⟩ := udp_size_state_rel_check_sources hM hRows relDrained (Or.inl hpostNone) hchk
  have hChkNone : uChecked.send_error = none := by
    unfold Udp.check_sources at hchk; obtain ⟨_, _, hchk⟩ := Library.bind_ok_inv hchk
    obtain ⟨_, _, hchk⟩ := Library.bind_ok_inv hchk; obtain ⟨_, _, hchk⟩ := Library.bind_ok_inv hchk
    cases Library.ok_inj hchk; exact hpostNone
  refine ⟨hReach', hLive', uChecked, esPre ++ .setSizes s.stack.sizes.1 s.stack.sizes.2 :: esPost,
    qDrained, taggedDrained, preRep, postRep, k, ipR,
    by simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc, List.singleton_append] using relChecked,
    hChkNone, by rw [hSzDrained], hSlotDrained, hPostEq, hIpAll,
    by rw [(Library.ok_inj ((TcpTop.set_device_mtu_same sameMtu.symm).symm.trans hmtu))]; exact hunb s.stack.turn control.holder⟩

#print axioms udp_send_error_drain_exact_trace
#print axioms set_sizes_loop1_exact_trace
#print axioms udp_sockets_set_sizes_native_exact
#print axioms udp_send_error_drain_preserves_size_rel
#print axioms set_sizes_loop1_preserves_size_rel
#print axioms udp_set_sizes_and_drain_preserves_size_rel
#print axioms udp_sockets_set_sizes_preserves_size_rel
#print axioms udpDynamicSizeInv_setSizes_step
#print axioms udp_size_state_rel_check_sources
#print axioms udp_set_sizes_and_drain_reaches_joined
#print axioms sync_sockets_slow_udp_size_change_replay

end StackGlue.Poll
