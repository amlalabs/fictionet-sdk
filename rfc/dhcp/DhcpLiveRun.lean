import DhcpRun
import DhcpClientLiveness

/-!
# An infinite client run that meets every rule

The premises of the liveness theorems of `DhcpClientLiveness` can hold. `W`
is an infinite client run that meets every client rule (`ClientLiveRunOk`)
and whose clock advances (`TimeAdvances`), and in it:

* the client binds 192.0.2.10 (the exchange of `DhcpRun`, steps 0 to 3);
* at T1 it unicasts its DHCPREQUEST to the leasing server (step 4), which
  does not answer;
* at T2 it broadcasts its DHCPREQUEST (step 5), which no server answers;
* at expiry it stops using the address and goes to INIT (step 6);
* it restarts and broadcasts a DHCPDISCOVER (step 7);
* no server answers, and it retransmits the DHCPDISCOVER at each backoff
  deadline from then on (steps 8 on): 4 s, 8 s, 16 s, 32 s, then every 64 s.

`live_premises` collects the facts: the run is correct, its clock advances,
and the premise of each liveness theorem holds at some step.
-/

namespace Dhcp

namespace Run

open Examples

/-- The DHCPREQUEST of RENEWING and REBINDING (Table 4, Table 5): 'ciaddr'
the leased 192.0.2.10, no 'server identifier', no 'requested IP address'. -/
def extendMsg : Message :=
  { discoverMessage with ciaddr := 0xC000020A, broadcast := false, opts := collect [(53, [3])] }

/-- Its octets. -/
def extendBytes : Bytes :=
  [1, 1, 6, 0, 0x12, 0x34, 0x56, 0x78, 0, 0, 0, 0, 192, 0, 2, 10] ++ List.replicate 12 0 ++
    [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0 ++ List.replicate 192 0 ++ cookie ++ [53, 1, 3, 255]

/-- RENEWING: from the leased address to the leasing server (§4.4.5). -/
def renewDest : Dest := ⟨some 0xC000020A, 0xC0000201, serverPort, false, none, 20⟩

/-- REBINDING: from the leased address to the limited broadcast (§4.4.5). -/
def rebindDest : Dest := ⟨some 0xC000020A, limitedBroadcast, serverPort, true, none, 20⟩

def s5 : ClientState :=
  { s4 with phase := .renewing, xid := extendMsg.xid, sentAt := 1800000, processStartedAt := 1800000 }

def s6 : ClientState := { s5 with phase := .rebinding, xid := extendMsg.xid, sentAt := 3150000 }

def s7 : ClientState := { s6 with phase := .init, lease := none, remembered := none, chosen := none }

def s8 : ClientState :=
  { s7 with
    phase := .selecting, xid := discoverMessage.xid, sentAt := 3600000,
    processStartedAt := 3600000, discoverSecs := discoverMessage.secs,
    discoverDst := limitedBroadcast, offers := [], chosen := none, lease := none,
    remembered := none, informAddr := none, unicastLeft := 0, lastDst := limitedBroadcast,
    broadcastTried := limitedBroadcast == limitedBroadcast }

/-- The time of the restart and of each retransmission after it: each comes at
the deadline `pol` gives for the word drawn for it. -/
def tailTime : Nat → Nat
  | 0 => 3600000
  | n + 1 => tailTime n + pol n (src.jitter 7 n)

/-- The DHCPDISCOVER the client sends at the restart and retransmits. -/
def discoverOut : List (ClientSend × Message × Bytes × Dest) :=
  [(.discover limitedBroadcast, discoverMessage, discover, bcastDest)]

/-- The infinite run. -/
def W : Nat → ClientRunStep
  | 0 => { s := s0, e := .boot none 0, s' := s1, out := discoverOut }
  | 1 => { s := s1, e := .recv offer false 100, s' := s2, out := [] }
  | 2 => { s := s2, e := .select offer 200, s' := s3,
           out := [(.requestSelecting offer s2.discoverSecs s2.discoverDst false, request,
             requestBytes, bcastDest)] }
  | 3 => { s := s3, e := .recv ack false 300, s' := s4, out := [] }
  | 4 => { s := s4, e := .timeT1 1800000, s' := s5,
           out := [(.requestRenewing 0xC000020A 0xC0000201, extendMsg, extendBytes, renewDest)] }
  | 5 => { s := s5, e := .timeT2 3150000, s' := s6,
           out := [(.requestRebinding 0xC000020A, extendMsg, extendBytes, rebindDest)] }
  | 6 => { s := s6, e := .expire 3600000, s' := s7, out := [] }
  | 7 => { s := s7, e := .boot none 3600000, s' := s8, out := discoverOut }
  | n + 8 => { s := s8, e := .retransmit (tailTime (n + 1)), s' := s8, out := discoverOut }

/-! ## The messages -/

set_option maxRecDepth 4096 in
theorem extend_conforms : Conforms extendBytes extendMsg := by
  refine ⟨⟨extendMsg, [(53, [3])], []⟩, ?_, rfl, rfl⟩
  with_unfolding_all rfl

theorem extend_send_must (s : ClientSend) (hs : s = .requestRenewing 0xC000020A 0xC0000201 ∨
    s = .requestRebinding 0xC000020A) : ClientSendMust 1 [2, 0, 0, 0, 0, 1] s extendMsg := by
  rcases hs with rfl | rfl
  all_goals
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, trivial⟩
    · decide +kernel
    · intro c
      unfold clientOptionRule Req.mustHold
      split <;> decide +revert +kernel

set_option maxRecDepth 4096 in
theorem extendBytes_length : extendBytes.length = 244 := rfl

theorem discover_out_facts :
    ClientSendMust 1 [2, 0, 0, 0, 0, 1] (.discover limitedBroadcast) discoverMessage ∧
      Conforms discover discoverMessage ∧ ClientDestOk (.discover limitedBroadcast) none bcastDest ∧
      DatagramSizeOk discover bcastDest ∧ discoverMessage.opts 61 = none ∧
      bcastDest.dstIp = limitedBroadcast := by
  obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := step0.2.2.2.2 _ (List.mem_singleton_self _)
  exact ⟨h1, h2, h3, h4, h5, rfl⟩

/-! ## Each step -/

theorem not_waiting_phase (p : ClientPhase) (h : p = .renewing ∨ p = .rebinding ∨ p = .init) :
    ¬ (p = .selecting ∨ p = .requesting ∨ p = .rebooting ∨ p = .informing) := by
  rcases h with rfl | rfl | rfl <;> simp

theorem step4 : ClientStepOk 1 [2, 0, 0, 0, 0, 1] none s4 (.timeT1 1800000) s5 (W 4).out := by
  refine ⟨ClientStep.renew s4 lease 1800000 extendMsg rfl rfl, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro l x _ hl hx hle
    simp only [s4, s3, s2, s1, Option.some.injEq] at hl
    subst hl
    simp only [lease, Option.some.injEq] at hx
    subst hx
    simp [ClientEvent.time] at hle
  · refine ⟨fun _ _ _ _ _ _ => by simp [s5], fun _ _ hp => by simp [s4] at hp⟩
  · intro x hx
    simp only [W, List.mem_singleton] at hx
    subst x
    refine ⟨extend_send_must _ (Or.inl rfl), extend_conforms, ⟨rfl, rfl, rfl, rfl⟩, ?_, rfl,
      fun h => absurd h (not_waiting_phase _ (Or.inl rfl)), Or.inl rfl⟩
    unfold DatagramSizeOk; rw [extendBytes_length]; decide

theorem step5 : ClientStepOk 1 [2, 0, 0, 0, 0, 1] none s5 (.timeT2 3150000) s6 (W 5).out := by
  refine ⟨ClientStep.rebind s5 lease 3150000 extendMsg rfl rfl ⟨3150000, rfl, le_refl _⟩,
    ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro l x _ hl hx hle
    simp only [s5, s4, s3, s2, s1, Option.some.injEq] at hl
    subst hl
    simp only [lease, Option.some.injEq] at hx
    subst hx
    simp [ClientEvent.time] at hle
  · refine ⟨fun _ _ hp => by simp [s5] at hp, fun _ _ _ _ _ _ => by simp [s6]⟩
  · intro x hx
    simp only [W, List.mem_singleton] at hx
    subst x
    refine ⟨extend_send_must _ (Or.inr rfl), extend_conforms, ⟨rfl, ⟨rfl, rfl⟩, rfl⟩, ?_, rfl,
      fun h => absurd h (not_waiting_phase _ (Or.inr (Or.inl rfl))), Or.inl rfl⟩
    unfold DatagramSizeOk; rw [extendBytes_length]; decide

theorem step6 : ClientStepOk 1 [2, 0, 0, 0, 0, 1] none s6 (.expire 3600000) s7 [] :=
  ⟨ClientStep.expire s6 lease 3600000 (Or.inr (Or.inr rfl)) rfl rfl, ⟨rfl, rfl⟩,
    fun _ _ _ _ _ _ => rfl,
    ⟨fun _ _ hp => by simp [s6] at hp, fun _ _ hp => by simp [s6] at hp⟩,
    fun _ hx => by cases hx⟩

theorem step7 : ClientStepOk 1 [2, 0, 0, 0, 0, 1] none s7 (.boot none 3600000) s8 discoverOut := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := discover_out_facts
  refine ⟨ClientStep.discover s7 3600000 limitedBroadcast 0 discoverMessage, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro l x hu; simp [ClientState.usesAddress, s7] at hu
  · exact ⟨fun _ _ hp => by simp [s7] at hp, fun _ _ hp => by simp [s7] at hp⟩
  · intro x hx
    simp only [discoverOut, List.mem_singleton] at hx
    subst x
    exact ⟨h1, h2, h3, h4, h5, fun _ => h6, Or.inl rfl⟩

theorem retransmitStep (t : Nat) :
    ClientStep s8 (.retransmit t) s8 (discoverOut.map fun x => (x.1, x.2.1)) :=
  ClientStep.retransmitDiscover s8 t limitedBroadcast discoverMessage rfl (Or.inl rfl)

theorem step_tail (t : Nat) :
    ClientStepOk 1 [2, 0, 0, 0, 0, 1] none s8 (.retransmit t) s8 discoverOut := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := discover_out_facts
  refine ⟨retransmitStep t, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro l x hu; simp [ClientState.usesAddress, s8] at hu
  · exact ⟨fun _ _ hp => by simp [s8] at hp, fun _ _ hp => by simp [s8] at hp⟩
  · intro x hx
    simp only [discoverOut, List.mem_singleton] at hx
    subst x
    exact ⟨h1, h2, h3, h4, h5, fun _ => h6, Or.inl rfl⟩

theorem W_step_ok (k : Nat) :
    ClientStepOk 1 [2, 0, 0, 0, 0, 1] none (W k).s (W k).e (W k).s' (W k).out := by
  match k with
  | 0 => exact step0
  | 1 => exact step1
  | 2 => exact step2
  | 3 => exact step3
  | 4 => exact step4
  | 5 => exact step5
  | 6 => exact step6
  | 7 => exact step7
  | n + 8 => exact step_tail _

/-! ## Across steps -/

theorem tailTime_step (n : Nat) : tailTime (n + 1) = tailTime n + 4000 * 2 ^ (min n 4) := by
  simp [tailTime, pol, src]

theorem tailTime_ge (n : Nat) : 3600000 + 4000 * n ≤ tailTime n := by
  induction n with
  | zero => simp [tailTime]
  | succ n ih =>
    rw [tailTime_step]
    have : 1 ≤ 2 ^ (min n 4) := Nat.one_le_two_pow
    nlinarith

theorem W_time_mono (k : Nat) : (W k).e.time ≤ (W (k + 1)).e.time := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | 7 => simp [W, ClientEvent.time, tailTime]
  | n + 8 =>
    show tailTime (n + 1) ≤ tailTime (n + 1 + 1)
    rw [tailTime_step (n + 1)]
    omega

theorem W_link (k : Nat) : (W k).s' = (W (k + 1)).s ∧ ClientDeadlineMust (W k).e.time (W (k + 1)) := by
  match k with
  | 0 => exact ⟨rfl, fun l hl => by simp [W, s1] at hl⟩
  | 1 => exact ⟨rfl, fun l hl => by simp [W, s2, s1] at hl⟩
  | 2 => exact ⟨rfl, fun l hl => by simp [W, s3, s2, s1] at hl⟩
  | 3 =>
    refine ⟨rfl, fun l hl => ?_⟩
    simp only [W, s4, s3, s2, s1, Option.some.injEq] at hl
    subst hl
    refine ⟨fun t _ ht => ?_, fun t hp _ => by simp [W, s4] at hp, fun t _ ht => ?_⟩ <;>
      simp only [lease, Option.some.injEq] at ht <;> subst ht <;> simp [W, ClientEvent.time]
  | 4 =>
    refine ⟨rfl, fun l hl => ?_⟩
    simp only [W, s5, s4, s3, s2, s1, Option.some.injEq] at hl
    subst hl
    refine ⟨fun t hp _ => by simp [W, s5] at hp, fun t _ ht => ?_, fun t _ ht => ?_⟩ <;>
      simp only [lease, Option.some.injEq] at ht <;> subst ht <;> simp [W, ClientEvent.time]
  | 5 =>
    refine ⟨rfl, fun l hl => ?_⟩
    simp only [W, s6, s5, s4, s3, s2, s1, Option.some.injEq] at hl
    subst hl
    refine ⟨fun t hp _ => by simp [W, s6] at hp, fun t hp _ => by simp [W, s6] at hp,
      fun t _ ht => ?_⟩
    simp only [lease, Option.some.injEq] at ht
    subst ht
    simp [W, ClientEvent.time]
  | 6 => exact ⟨rfl, fun l hl => by simp [W, s7] at hl⟩
  | 7 => exact ⟨rfl, fun l hl => by simp [W, s8] at hl⟩
  | n + 8 => exact ⟨rfl, fun l hl => by simp [W, s8] at hl⟩

theorem W_msgs (k : Nat) : ∀ x ∈ (W k).out, x.2.1.opts 61 = none ∧ x.2.1.opts 55 = none := by
  have hd : discoverMessage.opts 61 = none ∧ discoverMessage.opts 55 = none :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hr : request.opts 61 = none ∧ request.opts 55 = none := ⟨by decide +kernel, by decide +kernel⟩
  have he : extendMsg.opts 61 = none ∧ extendMsg.opts 55 = none :=
    ⟨by decide +kernel, by decide +kernel⟩
  match k with
  | 0 | 7 => intro x hx; simp only [W, discoverOut, List.mem_singleton] at hx; subst hx; exact hd
  | 1 | 3 | 6 => intro x hx; simp [W] at hx
  | 2 => intro x hx; simp only [W, List.mem_singleton] at hx; subst hx; exact hr
  | 4 | 5 => intro x hx; simp only [W, List.mem_singleton] at hx; subst hx; exact he
  | n + 8 => intro x hx; simp only [W, discoverOut, List.mem_singleton] at hx; subst hx; exact hd

theorem session_of_none (msgs : List Message)
    (h : ∀ m ∈ msgs, m.opts 61 = none ∧ m.opts 55 = none) : ClientSessionMust msgs := by
  intro i j _ hi hj
  have ha := h _ (List.getElem_mem hi)
  have hb := h _ (List.getElem_mem hj)
  refine ⟨by rw [ha.1, hb.1], fun _ l hl _ => ?_⟩
  rw [ha.2] at hl; cases hl

theorem W_xid (k : Nat) (last : Option UInt32) : XidMust id (src.xid k) last (W k) := by
  intro x hx _
  left
  have hd : discoverMessage.xid = 0x12345678 := rfl
  match k with
  | 0 | 7 => simp only [W, discoverOut, List.mem_singleton] at hx; subst hx; rfl
  | 1 | 3 | 6 => simp [W] at hx
  | 2 => simp only [W, List.mem_singleton] at hx; subst hx; rfl
  | 4 | 5 => simp only [W, List.mem_singleton] at hx; subst hx; rfl
  | n + 8 => simp only [W, discoverOut, List.mem_singleton] at hx; subst hx; rfl

/-! ## Retransmission deadlines -/

theorem ctx_W_small : clientRetryContext ((List.range 1).map W) = some (0, 0, 0) ∧
    clientRetryContext ((List.range 2).map W) = some (0, 0, 0) ∧
    clientRetryContext ((List.range 3).map W) = some (2, 0, 200) ∧
    clientRetryContext ((List.range 4).map W) = none ∧
    clientRetryContext ((List.range 5).map W) = none ∧
    clientRetryContext ((List.range 6).map W) = none ∧
    clientRetryContext ((List.range 7).map W) = none ∧
    clientRetryContext ((List.range 8).map W) = some (7, 0, 3600000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem ctx_W_tail (n : Nat) :
    clientRetryContext ((List.range (n + 8)).map W) = some (7, n, tailTime n) := by
  induction n with
  | zero => exact ctx_W_small.2.2.2.2.2.2.2
  | succ n ih =>
    rw [show n + 1 + 8 = (n + 8) + 1 by omega, List.range_succ, List.map_append, List.map_singleton,
      ctx_snoc, ih]
    simp [W, s8, discoverOut, ClientState.retryWaiting, ClientEvent.isRetransmit, ClientEvent.time,
      show s7.checking = none from rfl]

theorem W_retry (k : Nat) : ClientRetryDeadlineMust src pol ((List.range k).map W) (W k) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, _⟩ := ctx_W_small
  match k with
  | 0 => trivial
  | 1 =>
    unfold ClientRetryDeadlineMust; rw [c1]; intro _
    refine ⟨by decide, fun h => (by cases h), fun h => (by cases h), fun h => absurd h (by decide)⟩
  | 2 =>
    unfold ClientRetryDeadlineMust; rw [c2]; intro _
    refine ⟨by decide, fun h => (by cases h), fun h => (by cases h), fun h => absurd h (by decide)⟩
  | 3 =>
    unfold ClientRetryDeadlineMust; rw [c3]; intro _
    refine ⟨by decide, fun h => (by cases h), fun h => (by cases h), fun h => absurd h (by decide)⟩
  | 4 => unfold ClientRetryDeadlineMust; rw [c4]; trivial
  | 5 => unfold ClientRetryDeadlineMust; rw [c5]; trivial
  | 6 => unfold ClientRetryDeadlineMust; rw [c6]; trivial
  | 7 => unfold ClientRetryDeadlineMust; rw [c7]; trivial
  | n + 8 =>
    unfold ClientRetryDeadlineMust
    rw [ctx_W_tail]
    intro _
    have ht : (W (n + 8)).e.time = tailTime n + pol n (src.jitter 7 n) := rfl
    refine ⟨le_of_eq ht, fun _ => le_of_eq ht.symm, fun h => by simp [W] at h,
      fun _ => Or.inl rfl⟩

/-! ## The whole run -/

theorem W_get {n i : Nat} (h : i < ((List.range n).map W).length) : ((List.range n).map W)[i] = W i :=
  range_map_get W h

theorem W_prefix_ok (n : Nat) :
    ClientRunOk 1 [2, 0, 0, 0, 0, 1] none src pol id ((List.range n).map W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    cases n with
    | zero => simp at hr
    | succ n =>
      rw [List.range_succ_eq_map] at hr
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hr
      subst hr
      exact ⟨rfl, rfl, Or.inl rfl⟩
  · intro i hi
    rw [W_get, W_get]
    exact W_link i
  · intro r hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hr
    exact W_step_ok k
  · apply session_of_none
    intro m hm
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hr
    exact W_msgs k x hx
  · intro i hi
    rw [W_get, W_get]
    exact W_time_mono i
  · intro i hi
    rw [W_get]
    exact W_xid i _
  · intro i hi
    rw [W_get, range_map_take W (by simp at hi; omega)]
    exact W_retry i

theorem W_restart : ClientRestartMust W := by
  intro i hs hs' _
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 => simp [W, s1, s2, s3, s4, s5, s6, s7, s8] at hs hs'
  | 6 => exact ⟨7, by omega, none, 3600000, rfl, fun _ => rfl⟩
  | n + 8 => simp [W, s8] at hs'

theorem W_live : ClientLiveRunOk 1 [2, 0, 0, 0, 0, 1] none src pol id W :=
  ⟨W_prefix_ok, W_restart⟩

theorem W_time : TimeAdvances W := by
  intro T
  refine ⟨T + 8, ?_⟩
  show T ≤ tailTime (T + 1)
  have := tailTime_ge (T + 1)
  omega

/-- The premises of the liveness theorems hold together on a correct infinite
run whose clock advances: a BOUND client with T1 (step 3; renews at step 4),
a RENEWING client with T2 (step 4; rebinds at step 5), an address in use with
an expiry (step 3; expires at step 6), an outstanding DHCPDISCOVER (step 7;
retransmitted at step 8), and a fall back to INIT by expiry (step 6; restarts
at step 7). -/
theorem live_premises :
    ClientLiveRunOk 1 [2, 0, 0, 0, 0, 1] none src pol id W ∧ TimeAdvances W ∧
    ((W 3).s'.phase = .bound ∧ (W 3).s'.lease = some lease ∧ lease.t1 = some 1800000) ∧
    ((W 4).s'.phase = .renewing ∧ (W 4).s'.lease = some lease ∧ lease.t2 = some 3150000) ∧
    ((W 3).s'.usesAddress = true ∧ lease.expiry = some 3600000) ∧
    clientRetryContext ((List.range (7 + 1)).map W) = some (7, 0, 3600000) ∧
    ((W 6).s.phase ≠ .init ∧ (W 6).s'.phase = .init ∧ (∀ t, (W 6).e ≠ .release t) ∧
      (∀ t, (W 6).e ≠ .giveUp t)) :=
  ⟨W_live, W_time, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ctx_W_small.2.2.2.2.2.2.2,
    ⟨by simp [W, s6], rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩

#print axioms extend_conforms
#print axioms W_live
#print axioms W_time
#print axioms live_premises

end Run

end Dhcp
