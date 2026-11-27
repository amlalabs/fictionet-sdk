import DhcpBehavior

/-!
# A client run that meets every client rule

A concrete client run of the full configuration procedure of RFC 2131 §3.1:
the client starts, broadcasts a DHCPDISCOVER, collects a DHCPOFFER of
192.0.2.10 from server 192.0.2.1, broadcasts the DHCPREQUEST for it, and takes
the DHCPACK to BOUND. Every message it sends is given with its octets and
addressing. `dora_run_ok` proves the run meets `ClientRunOk`: every step is
allowed, every message meets every client MUST, conforms to the format, is
addressed as the rules require and fits its datagram, the 'xid's and the
retransmission deadlines are kept, and the messages obey the rules across
messages. Its retransmission strategy and 'xid' map meet the randomness MUSTs
of §4.1 (`pol_random`), so the client meets `ClientRunsOk` (`dora_runs_ok`).
It is a witness that does the work: it sends, selects and binds.
-/

namespace Dhcp

namespace Run

open Examples

/-- The client before it starts: INIT, Ethernet address 02:00:00:00:00:01. -/
def s0 : ClientState := {
  phase := .init
  xid := 0
  sentAt := 0
  processStartedAt := 0
  discoverSecs := 0
  discoverDst := limitedBroadcast
  offers := []
  chosen := none
  lease := none
  remembered := none
  informAddr := none
  unicastLeft := 0
  lastDst := limitedBroadcast
  broadcastTried := false
  clientId := none
  htype := 1
  hw := [2, 0, 0, 0, 0, 1]
  noReuse := [] }

/-- The broadcast addressing of the client's messages: from 0.0.0.0 to
0xffffffff, 'DHCP server' port, link-layer broadcast (§4.4.1). -/
def bcastDest : Dest := ⟨some 0, limitedBroadcast, serverPort, true, none, 20⟩

/-- The DHCPOFFER of 192.0.2.10 from server 192.0.2.1 for one hour. -/
def offer : Message :=
  { discoverMessage with
    op := .bootReply, yiaddr := 0xC000020A,
    opts := collect [(53, [2]), (54, [192, 0, 2, 1]), (51, [0, 0, 14, 16])] }

/-- The DHCPREQUEST for the offer: the DHCPOFFER's 'xid', 'requested IP
address' its 'yiaddr', 'server identifier' its server (§3.1 step 3, Table 5). -/
def request : Message :=
  { discoverMessage with
    opts := collect [(53, [3]), (50, [192, 0, 2, 10]), (54, [192, 0, 2, 1])] }

/-- The DHCPREQUEST's octets. -/
def requestBytes : Bytes :=
  packet [53, 1, 3, 50, 4, 192, 0, 2, 10, 54, 4, 192, 0, 2, 1, 255]

/-- The DHCPACK of 192.0.2.10 for one hour from server 192.0.2.1. -/
def ack : Message :=
  { discoverMessage with
    op := .bootReply, yiaddr := 0xC000020A,
    opts := collect [(53, [5]), (54, [192, 0, 2, 1]), (51, [0, 0, 14, 16])] }

/-- The lease the client records: from the DHCPREQUEST at time 0, one hour,
T1 and T2 at the §4.4.5 defaults. -/
def lease : Lease :=
  { addr := 0xC000020A, server := 0xC0000201, t1 := some 1800000, t2 := some 3150000,
    expiry := some 3600000 }

def s1 : ClientState :=
  { s0 with
    phase := .selecting, xid := discoverMessage.xid, sentAt := 0, processStartedAt := 0,
    discoverSecs := discoverMessage.secs, discoverDst := limitedBroadcast, offers := [],
    chosen := none, lease := none, remembered := none, informAddr := none, unicastLeft := 0,
    lastDst := limitedBroadcast, broadcastTried := limitedBroadcast == limitedBroadcast }

def s2 : ClientState := { s1 with offers := s1.offers ++ [offer] }

def s3 : ClientState :=
  { s2 with
    phase := .requesting, chosen := some offer, xid := request.xid, unicastLeft := 0,
    lastDst := s2.discoverDst, broadcastTried := s2.discoverDst == limitedBroadcast }

def s4 : ClientState :=
  { s3 with
    phase := .bound, lease := some lease, remembered := some lease,
    noReuse := if s3.phase = .requesting then s3.noReuse.filter (· ≠ lease.addr)
               else s3.noReuse }

/-- The run: start, offer and selection at 0 ms (the lease counts from the
selection's DHCPREQUEST, §4.4.1), the DHCPACK at 300 ms. -/
def run : List ClientRunStep := [
  { s := s0, e := .boot none 0, s' := s1,
    out := [(.discover limitedBroadcast, discoverMessage, discover, bcastDest)] },
  { s := s1, e := .recv offer false 0, s' := s2, out := [] },
  { s := s2, e := .select offer 0, s' := s3,
    out := [(.requestSelecting offer s2.discoverSecs s2.discoverDst false, request, requestBytes,
      bcastDest)] },
  { s := s3, e := .recv ack false 300, s' := s4, out := [] }]

/-! ## Each message's octets -/

set_option maxRecDepth 4096 in
theorem discover_conforms : Conforms discover discoverMessage := by
  refine ⟨⟨discoverMessage, [(53, [1])], []⟩, ?_, rfl, rfl⟩
  with_unfolding_all rfl

set_option maxRecDepth 4096 in
theorem request_conforms : Conforms requestBytes request := by
  refine ⟨⟨request, [(53, [3]), (50, [192, 0, 2, 10]), (54, [192, 0, 2, 1])], []⟩, ?_, rfl, rfl⟩
  with_unfolding_all rfl

/-! ## The facts about the messages the steps need -/

theorem offer_matches : s1.matches offer := by
  refine ⟨rfl, rfl, ?_⟩
  have h : offer.opts 61 = none := by decide +kernel
  show match offer.opts 61 with
    | some id => s1.clientId = some id
    | none => offer.htype = s1.htype ∧ offer.hwAddr = s1.hw
  rw [h]
  exact ⟨rfl, by decide +kernel⟩

theorem offer_selectable : selectableOffer offer :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ack_matches : s3.matches ack := by
  refine ⟨rfl, rfl, ?_⟩
  have h : ack.opts 61 = none := by decide +kernel
  show match ack.opts 61 with
    | some id => s3.clientId = some id
    | none => ack.htype = s3.htype ∧ ack.hwAddr = s3.hw
  rw [h]
  exact ⟨rfl, by decide +kernel⟩

theorem ack_lease : s3.LeaseOf ack lease := by
  have h51 : ack.durationOpt 51 = some (.seconds 3600) := by decide +kernel
  have h58 : ack.durationOpt 58 = none := by decide +kernel
  have h59 : ack.durationOpt 59 = none := by decide +kernel
  refine ⟨⟨rfl, by decide +kernel, by decide +kernel, ?_,
    leaseTimers_of_ordered h51 h58 h59 (fun h => by cases h) (Or.inl ⟨rfl, rfl⟩),
    by decide +kernel⟩, rfl⟩
  rw [h51]; rfl

/-! ## Each step -/

theorem step0 : ClientStepOk 1 [2, 0, 0, 0, 0, 1] none s0 (.boot none 0) s1
    [(.discover limitedBroadcast, discoverMessage, discover, bcastDest)] := by
  refine ⟨ClientStep.discover s0 0 limitedBroadcast 0 discoverMessage, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro l x hu; simp [ClientState.usesAddress, s0] at hu
  · exact ⟨fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp)⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    refine ⟨?_, discover_conforms, ?_, ?_, rfl, ?_, Or.inl rfl⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, trivial⟩
      · decide +kernel
      · intro c
        unfold clientOptionRule Req.mustHold
        split <;> decide +revert +kernel
    · exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · unfold DatagramSizeOk; decide +kernel
    · intro; rfl

theorem step1 : ClientStepOk 1 [2, 0, 0, 0, 0, 1] none s1 (.recv offer false 0) s2 [] :=
  ⟨ClientStep.collect s1 offer false 0 rfl offer_matches offer_selectable, ⟨rfl, rfl⟩,
    fun _ _ hu => (by simp [ClientState.usesAddress, s1] at hu),
    ⟨fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp)⟩, fun _ hx => by cases hx⟩

theorem step2 : ClientStepOk 1 [2, 0, 0, 0, 0, 1] none s2 (.select offer 0) s3
    [(.requestSelecting offer s2.discoverSecs s2.discoverDst false, request, requestBytes,
      bcastDest)] := by
  refine ⟨ClientStep.select s2 offer 0 0 request rfl (by simp [s2]) offer_selectable,
    ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro l x hu; simp [ClientState.usesAddress, s2, s1] at hu
  · exact ⟨fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp)⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    refine ⟨?_, request_conforms, ?_, ?_, ?_, ?_, trivial⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · decide +kernel
      · intro c
        unfold clientOptionRule Req.mustHold
        split <;> decide +revert +kernel
      · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun _ => rfl, rfl⟩
    · exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd rfl h, rfl⟩
    · unfold DatagramSizeOk; decide +kernel
    · decide +kernel
    · intro; rfl

theorem step3 : ClientStepOk 1 [2, 0, 0, 0, 0, 1] none s3 (.recv ack false 300) s4 [] :=
  ⟨ClientStep.ackBound s3 ack 300 lease (Or.inl rfl) ack_matches (by decide +kernel) ack_lease
      rfl (fun h => (by cases h)),
    ⟨rfl, rfl⟩, fun _ _ hu => (by simp [ClientState.usesAddress, s3, s2, s1] at hu),
    ⟨fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp)⟩, fun _ hx => by cases hx⟩

/-! ## The run -/

/-- The random words of this run: the client's first 'xid' is 0x12345678, and
the word drawn for each retransmission delay is 0. -/
def src : RandomSource := ⟨fun _ => 0x12345678, fun _ _ => 0⟩

/-- The client's retransmission strategy: before retransmission `k`, 4 s
doubled each time up to 64 s, plus 0 or 1 s by the low bit of the random word
(RFC 2131 §4.1: "randomized exponential backoff"). -/
def pol : Backoff := fun k w => 4000 * 2 ^ (min k 4) + 1000 * (w.toNat % 2)

/-- Summing `A + c * (w % 2)` over the first `2 m` words. -/
theorem foldl_range_even (A c : Nat) : ∀ (m a : Nat),
    (List.range (2 * m)).foldl (fun t w => t + (A + c * (w % 2))) a = a + 2 * m * A + c * m
  | 0, a => by simp
  | m + 1, a => by
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [e, List.range_succ, List.range_succ, List.foldl_append, List.foldl_append,
      foldl_range_even A c m a]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    rw [h1, h2]
    ring

theorem pol_mass (k : Nat) :
    backoffMass pol k = 2 ^ 32 * (4000 * 2 ^ (min k 4)) + 1000 * 2 ^ 31 := by
  unfold backoffMass pol
  have hw : ∀ w : Nat, (UInt32.ofNat w).toNat % 2 = w % 2 := by
    intro w
    simp only [UInt32.toNat_ofNat']
    exact Nat.mod_mod_of_dvd w (by decide)
  simp only [hw]
  have e : (2 : Nat) ^ 32 = 2 * 2 ^ 31 := by norm_num
  rw [e, foldl_range_even]
  ring

/-- The expected-delay target the strategy follows: 4 s doubled each time, up
to 64 s, as sums over all 2^32 words. -/
def target (k : Nat) : Nat := 2 ^ 32 * (4000 * 2 ^ (min k 4))

theorem target_general (N k : Nat) :
    min (N * 4000 * 2 ^ k / 1 ^ k) ((some (N * 64000)).getD (N * 4000 * 2 ^ k / 1 ^ k)) =
      N * (4000 * 2 ^ (min k 4)) := by
  simp only [Nat.one_pow, Nat.div_one, Option.getD_some]
  rcases Nat.lt_or_ge k 4 with hk | hk
  · rw [Nat.min_eq_left (by omega : k ≤ 4)]
    have h : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    have h' : N * 4000 * 2 ^ k ≤ N * 64000 := by
      calc N * 4000 * 2 ^ k ≤ N * 4000 * 2 ^ 4 := Nat.mul_le_mul_left _ h
        _ = N * 64000 := by rw [Nat.mul_assoc]; rfl
    rw [Nat.min_eq_left h', Nat.mul_assoc]
  · rw [Nat.min_eq_right hk]
    have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have h' : N * 64000 ≤ N * 4000 * 2 ^ k := by
      calc N * 64000 = N * 4000 * 2 ^ 4 := by rw [Nat.mul_assoc]; rfl
        _ ≤ N * 4000 * 2 ^ k := Nat.mul_le_mul_left _ h
    rw [Nat.min_eq_right h']
    rfl

theorem target_eq (k : Nat) :
    min (2 ^ 32 * 4000 * 2 ^ k / 1 ^ k) ((some (2 ^ 32 * 64000)).getD
      (2 ^ 32 * 4000 * 2 ^ k / 1 ^ k)) = target k :=
  target_general (2 ^ 32) k

theorem pol_close (k : Nat) :
    backoffMass pol k ≤ target k + 1000 * 2 ^ 32 ∧ target k ≤ backoffMass pol k + 1000 * 2 ^ 32 := by
  rw [pol_mass]
  unfold target
  constructor <;> omega

theorem pol_grows (k : Nat) (h : target k < target (k + 1)) :
    backoffMass pol k < backoffMass pol (k + 1) := by
  rw [pol_mass, pol_mass]
  unfold target at h
  omega

theorem pol_varies (k : Nat) : pol k 0 ≠ pol k 1 := by
  simp [pol]

theorem filter_parity_ge (A c d : Nat) (hc : c ≠ 0) : ∀ (m : Nat),
    m ≤ ((List.range (2 * m)).filter (fun w => (A + c * (w % 2)) != d)).length
  | 0 => Nat.zero_le _
  | m + 1 => by
    have ih := filter_parity_ge A c d hc m
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [e, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    rw [h1, h2]
    by_cases hA : A = d
    · subst hA
      simp [hc]; omega
    · simp [hA]; omega

theorem pol_spread (k d : Nat) :
    2 ^ 30 ≤ ((List.range (2 ^ 32)).filter (fun w => pol k (UInt32.ofNat w) != d)).length := by
  have hw : ∀ w : Nat, pol k (UInt32.ofNat w) = 4000 * 2 ^ (min k 4) + 1000 * (w % 2) := by
    intro w
    unfold pol
    simp only [UInt32.toNat_ofNat']
    rw [Nat.mod_mod_of_dvd w (by decide)]
  simp only [hw]
  have e : (2 : Nat) ^ 32 = 2 * 2 ^ 31 := by norm_num
  rw [e]
  have h := filter_parity_ge (4000 * 2 ^ (min k 4)) 1000 d (by decide) (2 ^ 31)
  have hle : (2 : Nat) ^ 30 ≤ 2 ^ 31 := by norm_num
  omega

/-- The strategy meets the randomness MUSTs (`ClientRandomMust`): a
randomized exponential backoff (`BackoffMust`, with mean delays 4 s
doubled up to 64 s, jitter ±1 s, and half the words at each offset), and a
one-to-one 'xid' map. -/
theorem pol_random : ClientRandomMust pol id := by
  refine ⟨⟨some 64000, 4000, 2, 1, 1000, ?_⟩, fun a b h => h⟩
  dsimp only
  have hmean : ∀ k, min (4000 * 2 ^ k / 1 ^ k) ((some 64000).getD (4000 * 2 ^ k / 1 ^ k)) =
      4000 * 2 ^ (min k 4) := by
    intro k
    have := target_general 1 k
    simpa only [Nat.one_mul] using this
  refine ⟨by decide, fun c hc => by cases hc; decide, Nat.one_pos, Nat.one_lt_two,
    by decide, by decide, fun k w => ?_, fun k => ?_, fun k hk => ?_, pol_spread⟩
  · rw [hmean k]
    unfold pol
    have hm : w.toNat % 2 ≤ 1 := by omega
    omega
  · rw [hmean k, pol_mass]
    constructor <;> omega
  · rw [hmean k, hmean (k + 1)] at hk
    rw [pol_mass, pol_mass]
    omega


/-- The retransmission context after each prefix of the run: the DHCPDISCOVER
is outstanding after the start and remains so while collecting offers in
SELECTING, and the DHCPREQUEST is outstanding after the selection. -/
theorem ctx1 : clientRetryContext (run.take 1) = some (0, 0, 0) := by decide +kernel
theorem ctx2 : clientRetryContext (run.take 2) = some (0, 0, 0) := by decide +kernel
theorem ctx3 : clientRetryContext (run.take 3) = some (2, 0, 0) := by decide +kernel

/-- The run meets every client rule. -/
theorem dora_run_ok : ClientRunOk 1 [2, 0, 0, 0, 0, 1] none src pol id run := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [run, List.head?_cons, Option.some.injEq] at hr
    subst hr
    exact ⟨rfl, rfl, Or.inl rfl⟩
  · intro i hi
    have hi' : i < 3 := by simp [run] at hi; omega
    rcases i with _ | _ | _ | i
    · exact ⟨rfl, fun l hl => by simp [run, s1] at hl⟩
    · exact ⟨rfl, fun l hl => by simp [run, s2, s1] at hl⟩
    · exact ⟨rfl, fun l hl => by simp [run, s3, s2, s1] at hl⟩
    · exact absurd hi' (by omega)
  · intro r hr
    simp only [run, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact step0
    · exact step1
    · exact step2
    · exact step3
  · intro i j hij hi hj
    have hi' : i < 2 := by simp [run] at hi; omega
    have hj' : j < 2 := by simp [run] at hj; omega
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0 hj1
    refine ⟨by decide +revert, fun _ l h _ => ?_⟩
    change discoverMessage.opts 55 = some l at h
    have h55 : discoverMessage.opts 55 = none := by decide +kernel
    rw [h55] at h; cases h
  · intro i hi
    have hi' : i < 3 := by simp [run] at hi; omega
    rcases i with _ | _ | _ | i
    · simp [run, ClientEvent.time]
    · simp [run, ClientEvent.time]
    · simp [run, ClientEvent.time]
    · exact absurd hi' (by omega)
  · intro i hi
    have hi' : i < 4 := by simp [run] at hi; omega
    rcases i with _ | _ | _ | _ | i
    · intro x hx _
      simp only [run, List.getElem_cons_zero, List.mem_singleton] at hx
      subst hx
      exact Or.inl rfl
    · intro x hx; simp [run] at hx
    · intro x hx hp
      simp only [run, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_singleton] at hx
      subst hx
      simp [ClientSend.picksXid] at hp
    · intro x hx; simp [run] at hx
    · exact absurd hi' (by omega)
  · intro i hi
    have hi' : i < 4 := by simp [run] at hi; omega
    rcases i with _ | _ | _ | _ | i
    · trivial
    · unfold ClientRetryDeadlineMust
      rw [ctx1]
      intro _
      refine ⟨(show (0 : Nat) ≤ 0 + 4000 by decide), fun h => (by cases h), fun h => (by cases h),
        fun h => ?_⟩
      exact absurd (show 0 + 4000 ≤ 0 from h) (by decide)
    · unfold ClientRetryDeadlineMust
      rw [ctx2]
      intro _
      refine ⟨(show (0 : Nat) ≤ 0 + 4000 by decide), fun h => (by cases h), fun h => (by cases h),
        fun h => ?_⟩
      exact absurd (show 0 + 4000 ≤ 0 from h) (by decide)
    · unfold ClientRetryDeadlineMust
      rw [ctx3]
      intro _
      refine ⟨(show (300 : Nat) ≤ 0 + 4000 by decide), fun h => (by cases h), fun h => (by cases h),
        fun h => ?_⟩
      exact absurd (show 0 + 4000 ≤ 300 from h) (by decide)
    · exact absurd hi' (by omega)


/-- The run ends BOUND with the lease of 192.0.2.10. -/
theorem dora_run_binds : (run.getLast?.map (·.s')).map (·.phase) = some .bound ∧
    (run.getLast?.map (·.s')).bind (·.lease) = some lease := ⟨rfl, rfl⟩

/-- The client rules over runs can be met by a client that does the work: with
a retransmission strategy and 'xid' map that meet the randomness MUSTs, the run
that discovers, selects, requests and binds is correct (`ClientRunsOk`). -/
theorem dora_runs_ok :
    ClientRunsOk 1 [2, 0, 0, 0, 0, 1] none (fun s r => s = src ∧ r = run) :=
  ⟨pol, id, pol_random, fun _ _ ⟨hs, hr⟩ => hs ▸ hr ▸ dora_run_ok⟩

#print axioms pol_random
#print axioms dora_runs_ok
#print axioms dora_run_ok
#print axioms dora_run_binds

end Run

end Dhcp
