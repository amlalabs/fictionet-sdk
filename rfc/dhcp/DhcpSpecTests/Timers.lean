import DhcpSpecTests.Core

namespace Dhcp
namespace SpecTests

open Examples
open Run

/-! ## `TimersReturned` and `ServerSendShould`: RFC 2131 §4.4.5 "The server
SHOULD return T1 and T2", under the MUSTs

The rule as first written (both timers in every DHCPOFFER and DHCPACK to a
DHCPREQUEST) contradicted the MUSTs on valid replies: a 1-second lease has
no T2 that meets `ServerTimesMust`, and a requested timer no rule selects
"MUST NOT" be returned (`ServerParamsMust`). `TimersReturned` asks for every
unrequested timer that a reply meeting every MUST can carry. -/

private instance shouldDec (r : Req) (p : Bool) : Decidable (r.shouldHold p) := by
  cases r <;> simp only [Req.shouldHold, Req.mustHold] <;> infer_instance

/-- An offer of 192.0.2.10 for `lease` (option 51 octets) with the message
option and the timer options `t`. -/
private def timedOffer (lease : Bytes) (t : List (UInt8 × Bytes)) : Message :=
  { offer with opts := collect ([(53, [2]), (54, [192, 0, 2, 1]), (51, lease), (56, [79, 75])] ++ t) }

/-- Options after those a code does not name leave its value alone. -/
private theorem collect_append_ne (l t : List (UInt8 × Bytes)) (c : UInt8)
    (h : ∀ p ∈ t, p.1 ≠ c) : collect (l ++ t) c = collect l c := by
  unfold collect
  rw [List.filter_append]
  have : t.filter (fun p => p.1 == c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp [h p hp]
  rw [this, List.append_nil]

/-- Two timed offers differ only in their timers. -/
private theorem timed_other (lease : Bytes) (t t' : List (UInt8 × Bytes))
    (ht : ∀ p ∈ t, p.1 = 58 ∨ p.1 = 59) (ht' : ∀ p ∈ t', p.1 = 58 ∨ p.1 = 59) (c : UInt8)
    (h58 : c ≠ 58) (h59 : c ≠ 59) : (timedOffer lease t').opts c = (timedOffer lease t).opts c := by
  have hn : ∀ (u : List (UInt8 × Bytes)), (∀ p ∈ u, p.1 = 58 ∨ p.1 = 59) → ∀ p ∈ u, p.1 ≠ c := by
    intro u hu p hp he
    rcases hu p hp with h | h <;> rw [he] at h
    · exact h58 h
    · exact h59 h
  show collect (_ ++ t') c = collect (_ ++ t) c
  rw [collect_append_ne _ _ _ (hn t' ht'), collect_append_ne _ _ _ (hn t ht)]

private theorem discover_requests (c : UInt8) : discoverMessage.requests c = false := by
  simp [Message.requests, Message.prl, discover_opts.1]

/-- `ServerParamsMust` with nothing selected, for a reply that carries no
configuration parameter but the timers (which, unrequested, only
`ServerTimesMust` and `TimersReturned` govern). -/
private theorem params_timers (m : Message)
    (hno : ∀ c, isConfigParam c = true → c ≠ 58 → c ≠ 59 → m.has c = false) :
    ServerParamsMust self (fun _ => none) (.offer discoverMessage) m := by
  refine ⟨fun c hc _ hr => ?_, fun c v _ h => (by cases h), ?_⟩
  · rcases hr with ⟨h58, h59⟩ | hr
    · exact hno c hc h58 h59
    · rw [show (ServerSend.offer discoverMessage).req = discoverMessage from rfl,
        discover_requests] at hr
      cases hr
  · intro m' _ _ _ _ _ _ _ _ _
    simp [carried]

/-- A timed offer carries no configuration parameter but the timers. -/
private theorem timed_no_config (lease : Bytes) (t : List (UInt8 × Bytes))
    (ht : ∀ p ∈ t, p.1 = 58 ∨ p.1 = 59) :
    ∀ c, isConfigParam c = true → c ≠ 58 → c ≠ 59 → (timedOffer lease t).has c = false := by
  intro c hc h58 h59
  have h51 : c ≠ 51 := by rintro rfl; revert hc; decide
  have h53 : c ≠ 53 := by rintro rfl; revert hc; decide
  have h54 : c ≠ 54 := by rintro rfl; revert hc; decide
  have h56 : c ≠ 56 := by rintro rfl; revert hc; decide
  have hn : ∀ p ∈ t, p.1 ≠ c := by
    intro p hp he
    rcases ht p hp with h | h <;> rw [he] at h
    · exact h58 h
    · exact h59 h
  unfold Message.has
  show (collect (_ ++ t) c).isSome = false
  rw [collect_append_ne _ _ _ hn]
  simp [collect, List.filter, beq_false_of_ne h51.symm, beq_false_of_ne h53.symm,
    beq_false_of_ne h54.symm, beq_false_of_ne h56.symm]

/-! ### The replies the negative witnesses name, with every MUST -/

/-- A 1-second offer with T1 of 0 seconds. -/
private def shortT1 : Message := timedOffer [0, 0, 0, 1] [(58, [0, 0, 0, 0])]

private def shortT1Bytes : Bytes :=
  replyHeader ++ List.replicate 192 0 ++ cookie ++
    [53, 1, 2, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 0, 1, 56, 2, 79, 75, 58, 4, 0, 0, 0, 0, 255]

private theorem shortT1_conforms : Conforms shortT1Bytes shortT1 :=
  conforms_of_check (by decide +kernel)

/-- A 2-second offer with T1 of 0 seconds and T2 of 1 second. -/
private def twoTimers : Message := timedOffer [0, 0, 0, 2] [(58, [0, 0, 0, 0]), (59, [0, 0, 0, 1])]

private def twoTimersBytes : Bytes :=
  replyHeader ++ List.replicate 192 0 ++ cookie ++
    [53, 1, 2, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 0, 2, 56, 2, 79, 75, 58, 4, 0, 0, 0, 0,
      59, 4, 0, 0, 0, 1, 255]

private theorem twoTimers_conforms : Conforms twoTimersBytes twoTimers :=
  conforms_of_check (by decide +kernel)

/-- The Table 3, §4.1 and §4.3 MUSTs of a timed offer. -/
private theorem timed_send_must (lease : Bytes) (t : List (UInt8 × Bytes))
    (hrule : ∀ c, (serverOptionRule (.offer discoverMessage) c).mustHold
      ((timedOffer lease t).has c))
    (hsid : (timedOffer lease t).serverId = some 0xC0000201)
    (htype : (timedOffer lease t).msgType = some (ServerSend.offer discoverMessage).type)
    (hlease : ((timedOffer lease t).durationOpt 51).isSome = true) :
    ServerSendMust self (.offer discoverMessage) (timedOffer lease t) := by
  refine ⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, Or.inl rfl, rfl, rfl, rfl,
    htype, hrule, ?_, ⟨0xC0000201, hsid, rfl⟩, hlease⟩
  intro id h
  change discoverMessage.opts 61 = some id at h
  rw [discover_opts.2.2.1] at h
  cases h

private theorem shortT1_musts :
    ServerSendMust self (.offer discoverMessage) shortT1 ∧ ServerTimesMust shortT1 ∧
      ServerParamsMust self (fun _ => none) (.offer discoverMessage) shortT1 ∧
      ServerBytesMust (.offer discoverMessage) shortT1Bytes ∧
      ServerOrderMust (.offer discoverMessage) shortT1 shortT1Bytes ∧
      ServerAddressMust (.offer discoverMessage) shortT1 := by
  refine ⟨timed_send_must _ _ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_,
    params_timers _ (timed_no_config _ _ (by simp)), ⟨fun rd hd h1 _ => ?_, ?_⟩, ?_, ?_⟩
  · intro c
    unfold serverOptionRule Req.mustHold
    split <;> decide +revert +kernel
  · have h51 : shortT1.durationOpt 51 = some (.seconds 1) := by decide +kernel
    have h58 : shortT1.durationOpt 58 = some (.seconds 0) := by decide +kernel
    have h59 : shortT1.durationOpt 59 = none := by decide +kernel
    unfold ServerTimesMust
    simp only [h51, h58, h59, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
    left
    decide
  · obtain ⟨rd', hd', hm, _⟩ := shortT1_conforms
    rw [hd] at hd'
    cases hd'
    rw [hm] at h1
    exact absurd h1 (by decide +kernel)
  · have hl : shortT1Bytes.length = 266 := by decide +kernel
    simp only [ServerSend.req, discover_opts.2.2.2, hl, ipUdpHeaders]
    decide
  · intro l hl
    change discoverMessage.opts 55 = some l at hl
    rw [discover_opts.1] at hl
    cases hl
  · simp only [ServerAddressMust]
    decide +kernel

private theorem twoTimers_musts :
    ServerSendMust self (.offer discoverMessage) twoTimers ∧ ServerTimesMust twoTimers ∧
      ServerParamsMust self (fun _ => none) (.offer discoverMessage) twoTimers ∧
      ServerBytesMust (.offer discoverMessage) twoTimersBytes ∧
      ServerOrderMust (.offer discoverMessage) twoTimers twoTimersBytes ∧
      ServerAddressMust (.offer discoverMessage) twoTimers := by
  refine ⟨timed_send_must _ _ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_,
    params_timers _ (timed_no_config _ _ (by simp)), ⟨fun rd hd h1 _ => ?_, ?_⟩, ?_, ?_⟩
  · intro c
    unfold serverOptionRule Req.mustHold
    split <;> decide +revert +kernel
  · have h51 : twoTimers.durationOpt 51 = some (.seconds 2) := by decide +kernel
    have h58 : twoTimers.durationOpt 58 = some (.seconds 0) := by decide +kernel
    have h59 : twoTimers.durationOpt 59 = some (.seconds 1) := by decide +kernel
    unfold ServerTimesMust
    simp only [h51, h58, h59, Option.map_some, Option.getD_some]
    left
    decide
  · obtain ⟨rd', hd', hm, _⟩ := twoTimers_conforms
    rw [hd] at hd'
    cases hd'
    rw [hm] at h1
    exact absurd h1 (by decide +kernel)
  · have hl : twoTimersBytes.length = 272 := by decide +kernel
    simp only [ServerSend.req, discover_opts.2.2.2, hl, ipUdpHeaders]
    decide
  · intro l hl
    change discoverMessage.opts 55 = some l at hl
    rw [discover_opts.1] at hl
    cases hl
  · simp only [ServerAddressMust]
    decide +kernel

/-- The lease of a reply `m'` that keeps the lease time option of `m`
(Table 3: MUST in a DHCPOFFER, so `TimersReturned` keeps it). -/
private theorem lease_kept (m m' : Message)
    (hother : ∀ c, c ≠ 58 → c ≠ 59 →
      m'.opts c = m.opts c ∨
        (m'.opts c = none ∧ serverOptionRule (.offer discoverMessage) c = .may ∧
          (isConfigParam c = true → (fun _ => (none : Option Bytes)) c = none))) :
    m'.durationOpt 51 = m.durationOpt 51 := by
  rcases hother 51 (by decide) (by decide) with h | ⟨_, hr, _⟩
  · simp only [Message.durationOpt, Message.value, h]
  · exact absurd hr (by decide)

/-- Positive witness: a 1-second lease with T1 of 0 seconds and no T2
returns every timer the MUSTs leave room for, since no T2 comes after any T1
and before the lease ends. -/
theorem timers_returned_short :
    TimersReturned self (fun _ => none) (.offer discoverMessage) shortT1 := by
  intro m' _ _ _ _ _ hother hdur _ _ htimes _ _ _ _ hsup c hc _ hhas
  rcases hc with rfl | rfl
  · decide +kernel
  · exfalso
    have hr : discoverMessage.requests 58 = false := discover_requests 58
    have h58 := hsup 58 (Or.inl rfl) hr (by decide +kernel)
    obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp (hdur 58 (Or.inl rfl) hr h58)
    obtain ⟨d2, hd2⟩ :=
      Option.isSome_iff_exists.mp (hdur 59 (Or.inr rfl) (discover_requests 59) hhas)
    have hl : m'.durationOpt 51 = some (.seconds 1) := by
      rw [lease_kept shortT1 m' hother]; decide +kernel
    simp only [ServerTimesMust, hl, hd1, hd2, Option.map_some, Option.getD_some] at htimes
    rcases htimes with ⟨h1, h2⟩ | ⟨h, _⟩
    · cases d1 <;> cases d2 <;> simp [durBefore, Duration.scale] at h1 h2
      omega
    · cases h

/-- Negative witness: a 1-second lease with no timers leaves out a T1 that
fits (0 seconds, before the default T2 of 0.875 seconds) in a reply that
meets every MUST (`shortT1`). -/
theorem timers_returned_missing_t1 :
    ¬ TimersReturned self (fun _ => none) (.offer discoverMessage) (timedOffer [0, 0, 0, 1] []) := by
  intro h
  obtain ⟨hs, ht, hp, hb, ho, ha⟩ := shortT1_musts
  have := h shortT1 shortT1Bytes rfl (Or.inl rfl) (Or.inl rfl)
    (fun c _ hr => by rw [show (ServerSend.offer discoverMessage).req = discoverMessage from rfl,
      discover_requests] at hr; cases hr)
    (fun c h58 h59 => Or.inl (timed_other _ _ _ (by simp) (by simp) c h58 h59))
    (fun c hc _ hm => by rcases hc with rfl | rfl <;> revert hm <;> decide +kernel)
    shortT1_conforms hs ht hp hb ho ha
    (fun c hc _ hm => by rcases hc with rfl | rfl <;> revert hm <;> decide +kernel)
    58 (Or.inl rfl) (discover_requests 58) (by decide +kernel)
  revert this
  decide +kernel

/-- Negative witness: a 2-second lease with T1 of 1 second alone, when T1 of
0 and T2 of 1 second fit together in a reply that meets every MUST
(`twoTimers`), does not return as many timers as it can. -/
theorem timers_returned_blocks_t2 :
    ¬ TimersReturned self (fun _ => none) (.offer discoverMessage)
      (timedOffer [0, 0, 0, 2] [(58, [0, 0, 0, 1])]) := by
  intro h
  obtain ⟨hs, ht, hp, hb, ho, ha⟩ := twoTimers_musts
  have := h twoTimers twoTimersBytes rfl (Or.inl rfl) (Or.inl rfl)
    (fun c _ hr => by rw [show (ServerSend.offer discoverMessage).req = discoverMessage from rfl,
      discover_requests] at hr; cases hr)
    (fun c h58 h59 => Or.inl (timed_other _ _ _ (by simp) (by simp) c h58 h59))
    (fun c hc _ hm => by rcases hc with rfl | rfl <;> revert hm <;> decide +kernel)
    twoTimers_conforms hs ht hp hb ho ha
    (fun c hc _ hm => by rcases hc with rfl | rfl <;> revert hm <;> decide +kernel)
    59 (Or.inr rfl) (discover_requests 59) (by decide +kernel)
  revert this
  decide +kernel

private theorem uint8_of_toNat (c : UInt8) : c = UInt8.ofNat c.toNat :=
  UInt8.ofNat_toNat.symm

private theorem range12 (k : Nat) (h1 : 50 ≤ k) (h2 : k ≤ 61) :
    k = 50 ∨ k = 51 ∨ k = 52 ∨ k = 53 ∨ k = 54 ∨ k = 55 ∨ k = 56 ∨ k = 57 ∨ k = 58 ∨ k = 59 ∨
      k = 60 ∨ k = 61 := by
  omega

/-- The Table 3 rules: each code for which `serverOptionRule` asks something
of a DHCPOFFER or DHCPACK to a DHCPREQUEST (50 to 61) is decided on the
message, and every other code is MAY there. -/
private theorem rules_should (s : ServerSend) (hs : s = .offer s.req ∨ s = .ackRequest s.req)
    (m : Message)
    (h : ∀ k, 50 ≤ k → k ≤ 61 →
      (serverOptionRule s (UInt8.ofNat k)).shouldHold (m.has (UInt8.ofNat k))) :
    ∀ c, (serverOptionRule s c).shouldHold (m.has c) := by
  intro c
  by_cases hc : 50 ≤ c.toNat ∧ c.toNat ≤ 61
  · rw [uint8_of_toNat c]
    exact h _ hc.1 hc.2
  · have hr : serverOptionRule s c = .may := by
      unfold serverOptionRule
      dsimp only
      split
      all_goals first
        | omega
        | (rcases hs with hs | hs <;> rw [hs] <;> rfl)
    rw [hr]
    trivial

/-- The DHCPOFFER of `DhcpRun` with the message option and T1 and T2 at the
§4.4.5 defaults of its one-hour lease. -/
private def fullOffer : Message :=
  timedOffer [0, 0, 14, 16] [(58, [0, 0, 7, 8]), (59, [0, 0, 12, 78])]

/-- Positive witness: that offer meets every reply SHOULD. -/
theorem send_should_offer :
    ServerSendShould self (fun _ => none) (.offer discoverMessage) none fullOffer := by
  refine ⟨rules_should _ (Or.inl rfl) _ ?_, trivial, trivial, ?_⟩
  · intro k h1 h2
    rcases range12 k h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide +kernel
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c hc _ _
    rcases hc with rfl | rfl <;> decide +kernel

/-- Negative witness: an offer without the 'message' option fails the Table 3
SHOULD. -/
theorem send_should_no_message :
    ¬ ServerSendShould self (fun _ => none) (.offer discoverMessage) none
      { fullOffer with opts := fun c => if c = 56 then none else fullOffer.opts c } := by
  intro h
  have := h.1 56
  revert this
  decide +kernel

/-! ## `ServerRunSendShould`: the DHCPACK against the DHCPOFFER it answers
(RFC 2131 §3.1 step 4) -/

/-- The DHCPACK of `DhcpRun` with this lease time, the message option and the timers `t`. -/
private def timedAck (lease : Bytes) (t : List (UInt8 × Bytes)) : Message :=
  { ack with opts := collect ([(53, [5]), (54, [192, 0, 2, 1]), (51, lease),
    (56, [79, 75])] ++ t) }

/-- A run of the server of `DhcpServerRun`: the DHCPOFFER `fullOffer` to the
DHCPDISCOVER, then the DHCPACK `a` to the DHCPREQUEST that answers it. -/
private def dora2 (a : Message) : List ServerRunStep :=
  [⟨0, db0, .recv iface discoverMessage (some (.offer discoverMessage, fullOffer, [], replyDest)), db0⟩,
   ⟨0, db0, .recv iface request (some (.ackRequest request, a, [], replyDest)), db1⟩]

/-- With no parameter requested and none configured, the §4.3.1 selection
selects nothing. -/
private theorem want_none (b : Option Binding) (hb : b = none) (req : Message)
    (hprl : req.opts 55 = none) (h60 : req.opts 60 = none) (want : UInt8 → Option Bytes)
    (h : cfg.SelectOk b (netOf req iface) req want) : want = fun _ => none := by
  funext c
  have hc := h c
  subst hb
  have hr : req.requests c = false := by simp [Message.requests, Message.prl, hprl]
  simp [ServerConfig.choices, hr, ServerConfig.later, cfg, h60] at hc
  exact hc

private theorem dora2_offerTo (a : Message) :
    offerTo cfg ((dora2 a).take 1) (cfg.key request iface) = some fullOffer := by
  have hk : cfg.key discoverMessage iface = cfg.key request iface := by decide +kernel
  simp [dora2, offerTo, hk]

/-- The DHCPACK with T1 and T2 as the offer gave them. -/
private def goodAck : Message := timedAck [0, 0, 14, 16] [(58, [0, 0, 7, 8]), (59, [0, 0, 12, 78])]

/-- The DHCPACK ten seconds later, when 3590 seconds of the lease are left: T1 and T2 are of those (§4.4.5). -/
private def laterAck : Message := timedAck [0, 0, 14, 6] [(58, [0, 0, 7, 3]), (59, [0, 0, 12, 69])]

/-- The ACK step of `dora2 a`, as `ServerRunSendShould` reads it. -/
private def ackShould (a : Message) : Prop :=
  ∀ want, cfg.SelectOk (db0.binding (cfg.key request iface)) (netOf request iface) request want →
    ∃ prior, ServerSendShould self want (.ackRequest request) prior a ∧
      (request.has 54 = true → request.requestedIp = some a.yiaddr ∧ match prior with
        | some o => offerTo cfg ((dora2 a).take 1) (cfg.key request iface) = some o ∧ o.yiaddr = a.yiaddr
        | none => BindingRetry db0 0 (cfg.key request iface) a ∧ ClassRetry cfg request iface a)

/-- Positive witness: a DHCPACK whose parameters are the offer's, or whose timers differ with the lease time, meets
`ServerRunSendShould` on the run. -/
theorem run_send_should_pos (a : Message) (is : a = goodAck ∨ a = laterAck) : ServerRunSendShould self cfg (dora2 a) := by
  intro i hi
  match i, hi with
  | 0, _ =>
    intro want hw
    rw [want_none _ rfl _ discover_opts.1 discover_opts.2.1 want hw]
    exact ⟨none, send_should_offer, trivial⟩
  | 1, _ =>
    show ackShould a
    intro want hw
    rw [want_none _ rfl _ request_opts.1 request_opts.2.1 want hw]
    refine ⟨some fullOffer, ?_, fun _ => ⟨?_, dora2_offerTo a, ?_⟩⟩
    all_goals try (rcases is with rfl | rfl <;> decide +kernel)
    refine ⟨rules_should _ (Or.inr rfl) _ ?_, trivial, ?_, ?_⟩ <;> rcases is with rfl | rfl
    iterate 2
      · intro k h1 h2
        rcases range12 k h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> decide +kernel
    iterate 2
      · intro c hcp ho hm same
        by_cases h58 : c = 58
        · subst h58; revert same; decide +kernel
        by_cases h59 : c = 59
        · subst h59; revert same; decide +kernel
        exfalso
        have h51 : c ≠ 51 := by rintro rfl; revert hcp; decide
        have h53 : c ≠ 53 := by rintro rfl; revert hcp; decide
        have h54' : c ≠ 54 := by rintro rfl; revert hcp; decide
        have h56 : c ≠ 56 := by rintro rfl; revert hcp; decide
        have hn : fullOffer.opts c = none := by
          simp [fullOffer, timedOffer, collect, List.filter, beq_false_of_ne h51.symm,
            beq_false_of_ne h53.symm, beq_false_of_ne h54'.symm, beq_false_of_ne h56.symm,
            beq_false_of_ne (Ne.symm h58), beq_false_of_ne (Ne.symm h59)]
        rw [Message.has, hn] at ho; cases ho
    iterate 2
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c hc _ _
        rcases hc with rfl | rfl <;> decide +kernel

/-- Negative witness: a DHCPACK with a T1 other than the offer's conflicts
with the DHCPOFFER the client answers. -/
theorem run_send_should_conflict :
    ¬ ServerRunSendShould self cfg (dora2 (timedAck [0, 0, 14, 16] [(58, [0, 0, 3, 232]), (59, [0, 0, 12, 78])])) := by
  intro h
  have h1 : ackShould (timedAck [0, 0, 14, 16] [(58, [0, 0, 3, 232]), (59, [0, 0, 12, 78])]) := h 1 (by decide)
  have h54 : request.has 54 = true := by decide +kernel
  obtain ⟨prior, hs, hp⟩ := h1 (fun _ => none)
    (select_none none rfl request request_opts.1 request_opts.2.1)
  have hp := (hp h54).2
  cases prior with
  | none =>
    obtain ⟨-, b, hb, -⟩ := hp.1
    cases hb
  | some o =>
  have hp := hp.1
  rw [dora2_offerTo] at hp
  cases hp
  have := hs.2.2.1
  have h58 := this 58 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert h58
  decide +kernel

#print axioms timers_returned_short
#print axioms timers_returned_missing_t1
#print axioms timers_returned_blocks_t2
#print axioms send_should_offer
#print axioms send_should_no_message
#print axioms run_send_should_pos
#print axioms run_send_should_conflict

/-! ## `TimersBoth`, `TimersBothPossible` and `ServerRunTimersBoth`: the
§4.4.5 rule as first written, and where it can hold

`timers_returned_both` shows `TimersReturned` asks for both timers wherever a
reply can carry them. The witnesses below show the first wording could not
stay: on a 1-second lease no reply carries both timers and meets every MUST,
and the reply that returns every timer it can (`shortT1`, which meets
`TimersReturned`) fails `TimersBoth`. -/

/-- The offer of a 2-second lease with T1 of 1 second alone: `twoTimers`
carries both timers there. -/
private def blockedT2 : Message := timedOffer [0, 0, 0, 2] [(58, [0, 0, 0, 1])]

/-- Positive witness: the offer with T1 and T2 at the §4.4.5 defaults carries
both timers. -/
theorem timers_both_full : TimersBoth fullOffer := by
  constructor <;> decide +kernel

/-- Negative witness: the 1-second offer with T1 alone does not carry both
timers, though it meets `TimersReturned` (`timers_returned_short`). -/
theorem timers_both_short : ¬ TimersBoth shortT1 := by
  intro h
  have h59 := h.2
  revert h59
  decide +kernel

/-- Positive witness: both timers can be returned for `blockedT2`, by the
reply `twoTimers` (T1 of 0 and T2 of 1 second), which meets every MUST. -/
theorem timers_both_possible_blocked :
    TimersBothPossible self (fun _ => none) (.offer discoverMessage) blockedT2 := by
  obtain ⟨hs, ht, hp, hb, ho, ha⟩ := twoTimers_musts
  refine ⟨twoTimers, twoTimersBytes, rfl, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_, twoTimers_conforms,
    hs, ht, hp, hb, ho, ha⟩
  · intro c _ hr
    rw [show (ServerSend.offer discoverMessage).req = discoverMessage from rfl,
      discover_requests] at hr
    cases hr
  · exact fun c h58 h59 => Or.inl (timed_other _ _ _ (by simp) (by simp) c h58 h59)
  · intro c hc
    rcases hc with rfl | rfl <;> decide +kernel

/-- Negative witness: on a 1-second lease both timers cannot be returned. No
reply that keeps `shortT1`'s lease and carries T1 and T2 as durations meets
`ServerTimesMust`: T2 would have to fall after T1 and before one second. -/
theorem timers_both_impossible_short :
    ¬ TimersBothPossible self (fun _ => none) (.offer discoverMessage) shortT1 := by
  intro h
  obtain ⟨m', _, _, _, _, _, hother, hdur, _, _, htimes, _⟩ := h
  obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp (hdur 58 (Or.inl rfl))
  obtain ⟨d2, hd2⟩ := Option.isSome_iff_exists.mp (hdur 59 (Or.inr rfl))
  have hl : m'.durationOpt 51 = some (.seconds 1) := by
    rw [lease_kept shortT1 m' hother]; decide +kernel
  simp only [ServerTimesMust, hl, hd1, hd2, Option.map_some, Option.getD_some] at htimes
  rcases htimes with ⟨h1, h2⟩ | ⟨h, _⟩
  · cases d1 <;> cases d2 <;> simp [durBefore, Duration.scale] at h1 h2
    omega
  · cases h

/-- A run of the server of `DhcpServerRun` that answers the DHCPDISCOVER
with the offer `o`. -/
private def offerRun (o : Message) : List ServerRunStep :=
  [⟨0, db0, .recv iface discoverMessage (some (.offer discoverMessage, o, [], replyDest)), db0⟩]

/-- Positive witness: the run whose offer and acknowledgement carry T1 and T2
at the §4.4.5 defaults returns both timers wherever it can. -/
theorem run_timers_both_pos : ServerRunTimersBoth self cfg (dora2 goodAck) :=
  run_send_should_timers_both (run_send_should_pos _ (.inl rfl))

/-- Negative witness: a run whose offer of a 2-second lease carries T1 alone,
where `twoTimers` carries both and meets every MUST. -/
theorem run_timers_both_blocked : ¬ ServerRunTimersBoth self cfg (offerRun blockedT2) := by
  intro h
  have h0 := h 0 (by decide)
  have hb : TimersBoth blockedT2 :=
    h0 (fun _ => none) (select_none none rfl discoverMessage discover_opts.1 discover_opts.2.1)
      timers_both_possible_blocked
  have h59 := hb.2
  revert h59
  decide +kernel

#print axioms timers_both_full
#print axioms timers_both_short
#print axioms timers_both_possible_blocked
#print axioms timers_both_impossible_short
#print axioms run_timers_both_pos
#print axioms run_timers_both_blocked


end SpecTests
end Dhcp
