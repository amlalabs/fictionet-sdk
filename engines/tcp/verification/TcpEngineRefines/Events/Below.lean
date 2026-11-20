import TcpEngineRefines.Events.Abort
import TcpEngineRefines.Events.Keeps
import TcpEngineRefines.ReportCount

/-! # Refusal, ICMP and path MTU updates

RFC 9293 sections 3.10.2, 3.9.2.2 and 3.7.1, RFC 1122 section
4.2.3.9, RFC 5681 section 3.1, and RFC 1191 and RFC 8201.
The IP service validates ICMP quotes and returns validated path updates.

`reject_core` refuses a pending request or reports an invalid command.
`icmp_core` ignores Source Quench, reports soft errors, requests path
discovery for Packet Too Big, and closes on hard errors.
`update_path_mid` changes the MSS and scales the congestion window when
the MSS shrinks, preserving released and staged effects.
`path_mtu_core` accepts family appropriate MTUs or reports invalid input.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 9293 section 3.10.2: refusing a pending request. -/
theorem reject_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s .Reject =
        ok ((TcpSpec.stepCore t c .reject).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c .reject).1 (TcpSpec.releasedBy t c .reject)
        (TcpSpec.stepCore t c .reject).2.1 := by
  have pending := state_is (y := types.State.Pending) mid.body.tcb.state
  by_cases h : t.state = .pending
  · obtain ⟨s', hs, hm⟩ := reject_mid W mid rcvBound
    exact ⟨s', by simp [rules.TcpConnection.command_core, rules.TcpConnection.reject_request, pending, state,
      h, hs, TcpSpec.stepCore, TcpSpec.quiet], by
      simpa [TcpSpec.stepCore, h, TcpSpec.quiet, TcpSpec.releasedBy] using hm⟩
  · obtain ⟨s', hs, -, hm⟩ := fail_mid W mid .Invalid (by simp)
    exact ⟨s', by simp [rules.TcpConnection.command_core, rules.TcpConnection.reject_request, pending, state,
      h, hs, TcpSpec.stepCore], by
      simpa [TcpSpec.stepCore, h, TcpSpec.releasedBy, error] using hm⟩

/-- RFC 9293 section 3.9.2.2 and RFC 1122 section 4.2.3.9: ICMP errors. -/
theorem icmp_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) (e : types.IcmpError) :
    ∃ s', rules.TcpConnection.below_core W.asRef W.asMut W.clone W.services s (.Icmp e) =
        ok ((TcpSpec.stepCore t c (.icmp (icmp e))).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.icmp (icmp e))).1
        (TcpSpec.releasedBy t c (.icmp (icmp e)))
        (TcpSpec.stepCore t c (.icmp (icmp e))).2.1 := by
  have closed := state_is (y := types.State.Closed) mid.body.tcb.state
  have heq (x : U8) (n : U8) : (x = n) ↔ x.val = n.val := by
    constructor
    · exact congrArg UScalar.val
    · exact UScalar.eq_of_val_eq
  have hle (x n : U8) : (x ≤ n) ↔ x.val ≤ n.val := Iff.rfl
  have hnot : decide (¬ e.ipv6 = true) = !e.ipv6 := by cases e.ipv6 <;> rfl
  have ite_ok {α : Type} (b : Bool) (x y : α) :
      (if b then ok x else ok y) = (ok (if b then x else y) : Result α) := by
    cases b <;> rfl
  have report : ∃ s', (if s.tcb.report_errors then
        rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s (.IcmpReport e)
      else ok s) = ok s' ∧
      Mid W s' a t [] (if t.reportErrors then [.icmpReport (icmp e)] else []) := by
    cases hr : s.tcb.report_errors
    · exact ⟨s, rfl, by simpa [← mid.body.tcb.reportErrors, hr] using mid⟩
    · obtain ⟨s', hs, -, hm⟩ := tell_mid W mid (.IcmpReport e) (by simp)
      exact ⟨s', hs, by simpa [← mid.body.tcb.reportErrors, hr, notice] using hm⟩
  have hard : ∃ s', (do
        let s1 ← rules.TcpConnection.flush W.asRef W.asMut W.clone W.services s .Closed
        let s2 ← if s.tcb.report_errors then
          rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s1 (.IcmpReport e)
          else ok s1
        let s3 ← rules.TcpConnection.fail W.asRef W.asMut W.clone W.services s2 .Refused
        rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s3 .Reset) = ok s' ∧
      Mid W s' a (TcpSpec.flush t) []
        ((if t.reportErrors then [.icmpReport (icmp e)] else []) ++ [.error .refused, .reset]) := by
    obtain ⟨s1, h1, m1⟩ := flush_mid W mid rcvBound
    cases hr : s.tcb.report_errors
    · obtain ⟨s2, h2, -, m2⟩ := fail_mid W m1 .Refused (by simp)
      obtain ⟨s3, h3, -, m3⟩ := tell_mid W m2 .Reset (by simp)
      exact ⟨s3, by simp [h1, h2, h3], by
        simpa [← mid.body.tcb.reportErrors, hr, notice, error] using m3⟩
    · obtain ⟨s2, h2, -, m2⟩ := tell_mid W m1 (.IcmpReport e) (by simp)
      obtain ⟨s3, h3, -, m3⟩ := fail_mid W m2 .Refused (by simp)
      obtain ⟨s4, h4, -, m4⟩ := tell_mid W m3 .Reset (by simp)
      exact ⟨s4, by simp [h1, h2, h3, h4], by
        simpa [← mid.body.tcb.reportErrors, hr, notice, error] using m4⟩
  obtain ⟨sr, hsr, mr⟩ := report
  have tooBig : ∃ s', (do
        let s1 ← if s.tcb.report_errors then
          rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s (.IcmpReport e) else ok s
        rules.TcpConnection.push_fx W.asRef W.asMut W.clone W.services s1 .PathDiscovery) = ok s' ∧
      Mid W s' a t []
        ((if t.reportErrors then [.icmpReport (icmp e)] else []) ++ [.pathDiscovery]) := by
    obtain ⟨s', hs, -, hm⟩ := push_fx_mid W mr .PathDiscovery
      (by cases t.reportErrors <;> simp) (by intro p h; cases h)
    exact ⟨s', by simp [hsr, hs], by simpa [effect] using hm⟩
  cases hi : e.ipv6 <;> simp only [rules.TcpConnection.below_core, TcpSpec.stepCore, TcpSpec.quiet,
    TcpSpec.releasedBy]
  all_goals unfold rules.TcpConnection.receive_icmp TcpSpec.receiveIcmp
  all_goals dsimp +instances only [icmp]
  all_goals simp only [ite_ok, closed, state, bind_ok, heq, hle, hnot]
  all_goals dsimp +instances only [state, icmp]
  all_goals simp only [show (0#u8 : U8).val = 0 from rfl,
    show (1#u8 : U8).val = 1 from rfl, show (2#u8 : U8).val = 2 from rfl,
    show (3#u8 : U8).val = 3 from rfl, show (4#u8 : U8).val = 4 from rfl,
    show (5#u8 : U8).val = 5 from rfl, show (11#u8 : U8).val = 11 from rfl,
    show (12#u8 : U8).val = 12 from rfl]
  all_goals simp only [hi, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.true_and, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
  all_goals
    split <;> try simp_all only [bind_ok]
    · exact ⟨s, rfl, mid⟩
    · split <;> try simp_all only
      · obtain ⟨s', hs, hm⟩ := tooBig
        exact ⟨s', by simp only [hs, bind_ok], by simpa only [icmp, hi, *] using hm⟩
      · split <;> try simp_all only [bind_ok]
        · exact ⟨sr, rfl, by simpa only [icmp, hi] using mr⟩
        · split <;> try simp_all only [bind_ok]
          · obtain ⟨s', hs, hm⟩ := hard
            exact ⟨s', by simp only [hs, bind_ok], by simpa only [icmp, hi, *] using hm⟩
          · exact ⟨s, rfl, mid⟩

theorem effective_mss_value (peer : Option U16) (ipv6 : Bool) (mtu opts stamps : U64) :
    ∃ mss, control.effective_mss peer ipv6 mtu opts stamps = ok mss ∧
      mss.val = TcpSpec.effectiveMss (peer.map (·.val)) ipv6 mtu.val opts.val stamps.val := by
  let offered : U64 := match peer with
    | none => if ipv6 then 1220#u64 else 536#u64
    | some n => UScalar.cast .U64 n
  let headers : U64 := if ipv6 then 60#u64 else 40#u64
  obtain ⟨p, hp, hpv⟩ := TableProofs.ok_of_spec (sub0_spec mtu headers)
  obtain ⟨q, hq, hqv⟩ := TableProofs.ok_of_spec (min64_spec offered p)
  obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec (sub0_spec q opts)
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (sub0_spec r stamps)
  refine ⟨m, ?_, ?_⟩
  · unfold control.effective_mss
    cases ipv6 <;> cases peer <;>
      simpa only [offered, headers, Bool.false_eq_true, ↓reduceIte, bind_ok] using
        (show (do let p ← control.sub0 mtu headers
                  let q ← control.min64 offered p
                  let r ← control.sub0 q opts
                  control.sub0 r stamps) = ok m by rw [hp, bind_ok, hq, bind_ok, hr, bind_ok, hm])
  · rw [hmv, hrv, hqv, hpv]
    cases ipv6 <;> cases peer <;>
      simp [offered, headers, TcpSpec.effectiveMss]

/-- RFC 9293 section 3.7.1 and RFC 5681 section 3.1: a path update. -/
theorem update_path_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (mtu : U64) :
    ∃ s', rules.TcpConnection.update_path W.asRef W.asMut W.clone W.services s mtu = ok s' ∧
      Mid W s' a (TcpSpec.updatePath t mtu.val) rel fx := by
  have r := mid.body.tcb
  obtain ⟨opts, hopts, hvopts⟩ := ip_option_bytes_spec W mid.body mid.frame.serves
  let stamps : U64 := if s.tcb.timestamps_active then 12#u64 else 0#u64
  obtain ⟨mss, hmss, hmv⟩ := effective_mss_value s.tcb.peer_mss s.tcb.ipv6 mtu opts stamps
  have stampv : stamps.val = if t.timestampsActive then 12 else 0 := by
    rw [← r.timestampsActive]
    dsimp only [stamps]
    cases s.tcb.timestamps_active <;> rfl
  have mssv : mss.val = TcpSpec.effectiveMss t.peerMss t.ipv6 mtu.val t.ipOptionBytes
      (if t.timestampsActive then 12 else 0) := by
    rw [hmv, r.peerMss, r.ipv6, hvopts, stampv]
  have keep : Keeps t (TcpSpec.updatePath t mtu.val) := by
    constructor <;> rfl
  unfold rules.TcpConnection.update_path
  simp only [hopts, bind_ok]
  have stamps_eq : (if s.tcb.timestamps_active then ok 12#u64 else ok 0#u64) =
      (ok stamps : Result U64) := by
    dsimp only [stamps]
    split <;> rfl
  rw [stamps_eq, bind_ok]
  change ∃ s', (do
    let mss ← control.effective_mss s.tcb.peer_mss s.tcb.ipv6 mtu opts stamps
    _) = ok s' ∧ _
  rw [hmss, bind_ok]
  by_cases shrinks : mss < s.tcb.congestion.mss
  · have shrinkv : mss.val < s.tcb.congestion.mss.val := shrinks
    obtain ⟨denom, hd, hdv⟩ := TableProofs.ok_of_spec (max64_spec 1#u64 s.tcb.congestion.mss)
    have denpos : 0 < denom.val := by rw [hdv]; simp
    have productBound : s.tcb.congestion.cwnd.val * mss.val < 2 ^ 128 := by
      have hc := s.tcb.congestion.cwnd.hBounds
      have hm' : mss.val ≤ 65575 := by
        have offered : (s.tcb.peer_mss.map (·.val)).getD
            (if s.tcb.ipv6 then 1220 else 536) ≤ 65535 := by
          cases s.tcb.peer_mss with
          | none => split <;> simp
          | some n =>
            have := n.hBounds
            simp only [UScalarTy.numBits] at this
            simp only [Option.map_some, Option.getD_some]
            omega
        rw [hmv, TcpSpec.effectiveMss]
        omega
      simp only [UScalarTy.numBits] at hc
      calc
        _ ≤ (2 ^ 64 - 1) * 65575 := Nat.mul_le_mul (by omega) hm'
        _ < _ := by decide
    obtain ⟨prod, hp, hpv⟩ := TableProofs.ok_of_spec
      (U128.mul_spec (x := UScalar.cast .U128 s.tcb.congestion.cwnd)
        (y := UScalar.cast .U128 mss) (by
          simp only [U64.cast_U128_val_eq]; scalar_tac))
    obtain ⟨scaled, hs, hsv⟩ := TableProofs.ok_of_spec
      (U128.div_spec (x := prod) (y := UScalar.cast .U128 denom) (by
        simp only [U64.cast_U128_val_eq]; scalar_tac))
    have scaledv : scaled.val = s.tcb.congestion.cwnd.val * mss.val / denom.val := by
      rw [hsv, hpv, U64.cast_U128_val_eq, U64.cast_U128_val_eq, U64.cast_U128_val_eq]
    have scaledle : scaled.val ≤ s.tcb.congestion.cwnd.val := by
      rw [scaledv]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm denom.val]
      apply Nat.mul_le_mul_left
      rw [hdv]
      change mss.val ≤ max 1 s.tcb.congestion.mss.val
      omega
    have castv : (UScalar.cast .U64 scaled).val = scaled.val := by
      rw [UScalar.cast_val_eq]
      simp only [UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt]
      have := s.tcb.congestion.cwnd.hBounds
      simp only [UScalarTy.numBits] at this
      omega
    obtain ⟨cwnd, hc, hcv⟩ := TableProofs.ok_of_spec
      (max64_spec 1#u64 (UScalar.cast .U64 scaled))
    let tc := { s.tcb with
      path_mtu := mtu
      congestion := { s.tcb.congestion with mss := mss, cwnd := cwnd } }
    have tr : TcbRel tc (TcpSpec.updatePath t mtu.val) :=
      { r with
        pathMtu := rfl
        congestion := by
          dsimp only [TcpSpec.updatePath]
          rw [← r.congestion]
          simp only [cong, tc, ← mssv, shrinkv, ↓reduceIte]
          congr 1
          rw [hcv, castv, scaledv, hdv]
          rfl }
    exact ⟨{ s with tcb := tc }, by simp only [shrinks, ↓reduceIte, lift, bind_ok,
      hp, hd, hs, hc, tc], mid_tcb mid tr keep (SendShape.keep keep rfl)⟩
  · let tc := { s.tcb with
      path_mtu := mtu
      congestion := { s.tcb.congestion with mss := mss } }
    have tr : TcbRel tc (TcpSpec.updatePath t mtu.val) :=
      { r with
        pathMtu := rfl
        congestion := by
          dsimp only [TcpSpec.updatePath]
          rw [← r.congestion]
          have hn : ¬mss.val < s.tcb.congestion.mss.val := shrinks
          simp [cong, tc, ← mssv, hn] }
    exact ⟨{ s with tcb := tc }, by simp only [shrinks, ↓reduceIte, tc],
      mid_tcb mid tr keep (SendShape.keep keep rfl)⟩

/-- RFC 1191 and RFC 8201: validate and install the path MTU. -/
theorem path_mtu_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) (mtu : U32) :
    ∃ s', rules.TcpConnection.below_core W.asRef W.asMut W.clone W.services s (.PathMtu mtu) =
        ok ((TcpSpec.stepCore t c (.pathMtu mtu.val)).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.pathMtu mtu.val)).1
        (TcpSpec.releasedBy t c (.pathMtu mtu.val))
        (TcpSpec.stepCore t c (.pathMtu mtu.val)).2.1 := by
  let m : U64 := UScalar.cast .U64 mtu
  have mv : m.val = mtu.val := by
    simp only [m, UScalar.cast_val_eq, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt]
    have := mtu.hBounds
    simp only [UScalarTy.numBits] at this
    omega
  have valid : rules.TcpConnection.mtu_valid W.asRef W.asMut W.clone W.services s m =
      ok (decide ((if t.ipv6 then 1280 else 68) ≤ mtu.val ∧
        mtu.val ≤ (if t.ipv6 then 65575 else 65535))) := by
    unfold rules.TcpConnection.mtu_valid
    rw [mid.body.tcb.ipv6]
    cases t.ipv6 <;> congr 1
  by_cases hv : (if t.ipv6 then 1280 else 68) ≤ mtu.val ∧
      mtu.val ≤ (if t.ipv6 then 65575 else 65535)
  · obtain ⟨s', hs, hm⟩ := update_path_mid W mid m
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.below_core, lift, bind_ok]
      change (do let b ← rules.TcpConnection.mtu_valid W.asRef W.asMut W.clone W.services s m
                 if b then do
                   let s' ← rules.TcpConnection.update_path W.asRef W.asMut W.clone W.services s m
                   ok (false, s')
                 else do
                   let s' ← rules.TcpConnection.fail W.asRef W.asMut W.clone W.services s .Invalid
                   ok (false, s')) = _
      simp [valid, hv, hs, TcpSpec.stepCore]
    · simpa [TcpSpec.stepCore, hv, TcpSpec.releasedBy, mv] using hm
  · obtain ⟨s', hs, -, hm⟩ := fail_mid W mid .Invalid (by simp)
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.below_core, lift, bind_ok]
      change (do let b ← rules.TcpConnection.mtu_valid W.asRef W.asMut W.clone W.services s m
                 if b then do
                   let s' ← rules.TcpConnection.update_path W.asRef W.asMut W.clone W.services s m
                   ok (false, s')
                 else do
                   let s' ← rules.TcpConnection.fail W.asRef W.asMut W.clone W.services s .Invalid
                   ok (false, s')) = _
      simp [valid, hv, hs, TcpSpec.stepCore]
    · simpa [TcpSpec.stepCore, hv, TcpSpec.releasedBy, error] using hm

#print axioms reject_core
#print axioms icmp_core
#print axioms update_path_mid
#print axioms path_mtu_core

end TcpEngineRefines
