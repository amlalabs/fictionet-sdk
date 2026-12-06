import DhcpBehavior

/-!
# The DHCP client rules, proved about themselves

Properties of the client state machine of `DhcpBehavior` (RFC 2131 Figure 5,
§3.1, §3.2, §4.4), from the rules alone.

* Never stuck. In every state the client can reach, every message it receives
  has an allowed step when its address check found no conflict
  (`recv_total`), and, in REQUESTING and REBOOTING, where the RFC has the client
  check the address, also when the check found one (`recv_inUse_total`). This
  needs two facts every reachable state has (`ClientInv`, `clientInv_reach`).
* Doing nothing does not meet the rules. A start sends a DHCPDISCOVER
  (`boot_sends`), and a client step that sends nothing on a start is not a
  correct step (`silent_boot_fails`); likewise T1 (`renew_sends`), T2
  (`rebind_sends`), selecting an offer (`select_sends`) and a retransmission
  (`retransmit_sends`).
* Liveness. A usable matching DHCPACK in REQUESTING or REBOOTING completes the
  handshake: every allowed step goes to BOUND with a lease the DHCPACK gives,
  or keeps that lease while the client checks its address
  (`usable_ack_binds`); in RENEWING and REBINDING it renews the lease
  (`usable_ack_renews`). Once a lease's expiry has come, the next correct step
  stops using the address (`expiry_ends_use`). Both premises hold on concrete
  states and messages (`usable_ack_binds_premise`, `expiry_ends_use_premise`).
-/

namespace Dhcp

/-! ## Reachable states -/

/-- The states a client reaches from `init` by allowed steps. -/
inductive ClientReach (init : ClientState) : ClientState → Prop
  | start : ClientReach init init
  | step {s : ClientState} {e : ClientEvent} {s' : ClientState}
      {out : List (ClientSend × Message)} :
      ClientReach init s → ClientStep s e s' out → ClientReach init s'

/-- Two facts every reachable state has: in REBOOTING the remembered address
is one the client may reuse, and in RENEWING and REBINDING the client holds a
lease. -/
def ClientInv (s : ClientState) : Prop :=
  (s.phase = .rebooting → ∀ l, s.remembered = some l → l.addr ∉ s.noReuse) ∧
  ((s.phase = .renewing ∨ s.phase = .rebinding) → s.lease.isSome = true)

theorem clientInv_step {s s' : ClientState} {e : ClientEvent} {out : List (ClientSend × Message)}
    (h : ClientInv s) (hs : ClientStep s e s' out) : ClientInv s' := by
  cases hs with
  | reboot l now dst budget m _ _ _ hn =>
    refine ⟨fun _ l' hl' => ?_, fun hp => by simp at hp⟩
    simp only [Option.some.injEq] at hl'
    subst hl'
    exact hn
  | renew l now m _ hl => exact ⟨fun hp => by simp at hp, fun _ => by simp [hl]⟩
  | rebind l now m _ hl _ => exact ⟨fun hp => by simp at hp, fun _ => by simp [hl]⟩
  | discard => exact h
  | selectingDiscard => exact h
  | unusableAck => exact h
  | collect m u now hp _ _ => exact ⟨fun h' => by simp_all, fun h' => by simp_all⟩
  | retransmitReboot l now dst m hp hr _ => exact ⟨fun _ => h.1 hp, fun h' => by simp_all⟩
  | retransmitRenew l now m hp hl => exact ⟨fun h' => by simp_all, fun _ => by simp [hl]⟩
  | retransmitRebind l now m hp hl => exact ⟨fun h' => by simp_all, fun _ => by simp [hl]⟩
  | retransmitDiscover now dst m hp _ => exact ⟨fun h' => by simp_all, fun h' => by simp_all⟩
  | retransmitRequest o now dst m hp _ _ => exact ⟨fun h' => by simp_all, fun h' => by simp_all⟩
  | retransmitInform a now dst m hp _ _ => exact ⟨fun h' => by simp_all, fun h' => by simp_all⟩
  | ackCheck m u now l hp _ _ _ _ _ _ =>
    exact ⟨fun h' => h.1 h', fun h' => by rcases hp with hp | hp <;> simp_all⟩
  | checkDiscard => exact h
  | begin r now _ =>
    refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> cases r <;> simp at h'
  | _ => exact ⟨fun h' => by simp at h', fun h' => by simp at h'⟩

theorem clientInv_reach {init s : ClientState} (h0 : ClientInv init) (hr : ClientReach init s) :
    ClientInv s := by
  induction hr with
  | start => exact h0
  | step _ hs ih => exact clientInv_step ih hs

/-- A client that has not started a reboot or a renewal has the facts: in
INIT and INIT-REBOOT. -/
theorem clientInv_start (s : ClientState) (hp : s.phase = .init ∨ s.phase = .initReboot) :
    ClientInv s := by
  rcases hp with hp | hp <;> exact ⟨fun h => by simp_all, fun h => by simp_all⟩

/-! ## Never stuck -/

/-- The requested address in REBOOTING is the remembered one. -/
theorem requested_rebooting {s : ClientState} {a : IPv4} (hp : s.phase = .rebooting)
    (h : s.requested = some a) : ∃ r, s.remembered = some r ∧ r.addr = a := by
  simp only [ClientState.requested, hp] at h
  cases hr : s.remembered with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact ⟨r, rfl, Option.some.inj h⟩

/-- In every reachable state, every message the client receives has an
allowed step, when the client's address check found no conflict. -/
theorem recv_total {s : ClientState} (hinv : ClientInv s) (m : Message) (now : Nat) :
    ∃ s' out, ClientStep s (.recv m false now) s' out := by
  classical
  have waiting : ∀ (hp : s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
      s.phase = .rebinding), ∃ s' out, ClientStep s (.recv m false now) s' out := by
    intro hp
    by_cases hmatch : s.matches m
    · by_cases ha : m.msgType = some .ack
      · by_cases hl : ∃ l, s.LeaseOf m l
        · obtain ⟨l, hl⟩ := hl
          cases hx : ltT (some now) l.expiry
          · exact ⟨_, _, .expiredAck s m now l hp hmatch ha hl hx⟩
          · rcases hp with hp | hp | hp | hp
            · exact ⟨_, _, .ackBound s m now l (Or.inl hp) hmatch ha hl hx
                (fun h => by rw [hp] at h; cases h)⟩
            · refine ⟨_, _, .ackBound s m now l (Or.inr hp) hmatch ha hl hx (fun _ => ?_)⟩
              obtain ⟨r, hr, ha'⟩ := requested_rebooting hp hl.2
              rw [← ha']
              exact hinv.1 hp r hr
            · obtain ⟨l0, hl0⟩ := Option.isSome_iff_exists.1 (hinv.2 (Or.inl hp))
              exact ⟨_, _, .reacquire s l0 l m now (Or.inl hp) hl0 hmatch ha hl hx⟩
            · obtain ⟨l0, hl0⟩ := Option.isSome_iff_exists.1 (hinv.2 (Or.inr hp))
              exact ⟨_, _, .reacquire s l0 l m now (Or.inr hp) hl0 hmatch ha hl hx⟩
        · exact ⟨_, _, .unusableAck s m false now hp hmatch ha hl⟩
      · by_cases hn : m.msgType = some .nak
        · exact ⟨_, _, .nak s m false now hp hmatch hn⟩
        · exact ⟨_, _, .discard s m false now (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hp, fun ⟨_, h⟩ => h.elim ha hn⟩)))))⟩
    · exact ⟨_, _, .discard s m false now (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hp, fun ⟨h, _⟩ => hmatch h⟩)))))⟩
  cases hp : s.phase with
  | init => exact ⟨_, _, .discard s m false now (Or.inr (Or.inr (Or.inl hp)))⟩
  | initReboot => exact ⟨_, _, .discard s m false now (Or.inr (Or.inr (Or.inr (Or.inl hp))))⟩
  | bound => exact ⟨_, _, .discard s m false now (Or.inl hp)⟩
  | informed => exact ⟨_, _, .discard s m false now (Or.inr (Or.inl hp))⟩
  | selecting =>
    by_cases hc : s.matches m ∧ selectableOffer m
    · exact ⟨_, _, .collect s m false now hp hc.1 hc.2⟩
    · exact ⟨_, _, .selectingDiscard s m false now hp hc⟩
  | informing =>
    by_cases hc : s.matches m ∧ m.msgType = some .ack
    · exact ⟨_, _, .informAck s m false now hp hc.1 hc.2⟩
    · exact ⟨_, _, .discard s m false now (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hc⟩)))))⟩
  | requesting => exact waiting (Or.inl hp)
  | rebooting => exact waiting (Or.inr (Or.inl hp))
  | renewing => exact waiting (Or.inr (Or.inr (Or.inl hp)))
  | rebinding => exact waiting (Or.inr (Or.inr (Or.inr hp)))

/-- In REQUESTING and REBOOTING, where the client checks the offered address
(RFC 2131 §3.1 step 5, §3.2 step 3, §4.4.1), every message has an allowed
step also when the check found the address in use. -/
theorem recv_inUse_total {s : ClientState} (hp : s.phase = .requesting ∨ s.phase = .rebooting)
    (m : Message) (now : Nat) : ∃ s' out, ClientStep s (.recv m true now) s' out := by
  classical
  have hp4 : s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
      s.phase = .rebinding := by rcases hp with h | h <;> simp [h]
  by_cases hmatch : s.matches m
  · by_cases ha : m.msgType = some .ack
    · by_cases hl : ∃ l, s.LeaseOf m l
      · obtain ⟨l, hl⟩ := hl
        exact ⟨_, _, .ackDecline s m now l.server m hp hmatch ha ⟨l, hl⟩ hl.1.2.1⟩
      · exact ⟨_, _, .unusableAck s m true now hp4 hmatch ha hl⟩
    · by_cases hn : m.msgType = some .nak
      · exact ⟨_, _, .nak s m true now hp4 hmatch hn⟩
      · exact ⟨_, _, .discard s m true now (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hp4, fun ⟨_, h⟩ => h.elim ha hn⟩)))))⟩
  · exact ⟨_, _, .discard s m true now (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hp4, fun ⟨h, _⟩ => hmatch h⟩)))))⟩

/-- Every reachable state has an allowed step on every received message. -/
theorem reach_recv_total {init s : ClientState} (h0 : ClientInv init) (hr : ClientReach init s)
    (m : Message) (now : Nat) : ∃ s' out, ClientStep s (.recv m false now) s' out :=
  recv_total (clientInv_reach h0 hr) m now

/-! ## Doing nothing does not meet the rules -/

/-- A start without a remembered lease sends a DHCPDISCOVER (§4.4.1). -/
theorem boot_sends {s s' : ClientState} {now : Nat} {out : List (ClientSend × Message)}
    (h : ClientStep s (.boot none now) s' out) : ∃ dst m, out = [(.discover dst, m)] := by
  cases h with
  | discover _ dst _ m => exact ⟨dst, m, rfl⟩

/-- A client step that sends nothing on a start is not a correct step. -/
theorem silent_boot_fails (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (s s' : ClientState) (now : Nat) : ¬ ClientStepOk htype hw known s (.boot none now) s' [] := by
  rintro ⟨h, _⟩
  obtain ⟨_, _, ho⟩ := boot_sends h
  cases ho

/-- Selecting an offer sends the DHCPREQUEST (§3.1 step 3). -/
theorem select_sends {s s' : ClientState} {o : Message} {now : Nat}
    {out : List (ClientSend × Message)} (h : ClientStep s (.select o now) s' out) :
    ∃ m, out = [(.requestSelecting o s.discoverSecs s.discoverDst false, m)] := by
  cases h with
  | select _ _ _ m => exact ⟨m, rfl⟩

/-- At T1 the client sends the DHCPREQUEST to its leasing server (§4.4.5). -/
theorem renew_sends {s s' : ClientState} {now : Nat} {out : List (ClientSend × Message)}
    (h : ClientStep s (.timeT1 now) s' out) :
    ∃ l m, s.lease = some l ∧ out = [(.requestRenewing l.addr l.server, m)] := by
  cases h with
  | renew l _ m _ hl => exact ⟨l, m, hl, rfl⟩

/-- At T2 the client broadcasts the DHCPREQUEST (§4.4.5). -/
theorem rebind_sends {s s' : ClientState} {now : Nat} {out : List (ClientSend × Message)}
    (h : ClientStep s (.timeT2 now) s' out) :
    ∃ l m, s.lease = some l ∧ out = [(.requestRebinding l.addr, m)] := by
  cases h with
  | rebind l _ m _ hl _ => exact ⟨l, m, hl, rfl⟩

/-- A retransmission sends a message (§4.1). -/
theorem retransmit_sends {s s' : ClientState} {now : Nat} {out : List (ClientSend × Message)}
    (h : ClientStep s (.retransmit now) s' out) : out ≠ [] := by
  cases h <;> simp

/-! ## Liveness -/

/-- A usable matching DHCPACK in REQUESTING or REBOOTING, with no DHCPACK's
address under check and the address not found in use, completes the
handshake: every allowed step goes to BOUND with a lease the DHCPACK gives,
or keeps that lease to check its address first (§3.1 step 5, §3.2 step 3,
§4.4.1). -/
theorem usable_ack_binds {s s' : ClientState} {m : Message} {now : Nat} {l : Lease}
    {out : List (ClientSend × Message)}
    (hp : s.phase = .requesting ∨ s.phase = .rebooting) (hm : s.matches m)
    (ha : m.msgType = some .ack) (hl : s.LeaseOf m l) (hx : ltT (some now) l.expiry = true)
    (hck : s.checking = none)
    (hs : ClientStep s (.recv m false now) s' out) :
    (s'.phase = .bound ∧ out = [] ∧ ∃ l', s'.lease = some l' ∧ s.LeaseOf m l') ∨
      (s'.phase = s.phase ∧ out = [] ∧ ∃ l', s'.checking = some l' ∧ s.LeaseOf m l') := by
  cases hs with
  | ackBound _ _ l' _ _ _ hl' _ _ => exact Or.inl ⟨rfl, rfl, l', rfl, hl'⟩
  | ackCheck _ _ _ l' _ _ _ _ hl' _ _ => exact Or.inr ⟨rfl, rfl, l', rfl, hl'⟩
  | checkDiscard _ _ _ _ hc _ _ => rw [hck] at hc; cases hc
  | collect _ _ _ hs' _ _ => rcases hp with h | h <;> rw [hs'] at h <;> cases h
  | selectingDiscard _ _ _ hs' _ => rcases hp with h | h <;> rw [hs'] at h <;> cases h
  | nak _ _ _ _ _ hn => rw [ha] at hn; cases hn
  | discard _ _ _ hd =>
    rcases hd with h | h | h | h | ⟨_, hn⟩ | ⟨h, _⟩
    all_goals first
      | (rcases hp with h' | h' <;> rw [h'] at h <;> cases h)
      | exact absurd ⟨hm, Or.inl ha⟩ hn
  | unusableAck _ _ _ _ _ _ hn => exact absurd ⟨l, hl⟩ hn
  | informAck _ _ _ hs' _ _ => rcases hp with h | h <;> rw [hs'] at h <;> cases h
  | reacquire _ _ _ _ hs' => rcases hp with h | h <;> rcases hs' with h' | h' <;>
      rw [h'] at h <;> cases h
  | expiredAck _ _ l' _ _ _ hl' hx' =>
    -- The lease's expiry is the DHCPACK's, whichever lease is taken.
    have e1 := hl.1.2.2.2.1
    have e2 := hl'.1.2.2.2.1
    have hsame : l.expiry = l'.expiry := by
      revert e1 e2
      cases m.durationOpt 51 with
      | none => intro e; exact e.elim
      | some d => cases d <;> intro e1 e2 <;> simp_all
    rw [hsame, hx'] at hx
    cases hx

/-- A usable matching DHCPACK in RENEWING or REBINDING renews the lease
(§4.4.5): every allowed step goes to BOUND with a lease the DHCPACK gives. -/
theorem usable_ack_renews {s s' : ClientState} {m : Message} {now : Nat} {l : Lease}
    {out : List (ClientSend × Message)}
    (hp : s.phase = .renewing ∨ s.phase = .rebinding) (hm : s.matches m)
    (ha : m.msgType = some .ack) (hl : s.LeaseOf m l) (hx : ltT (some now) l.expiry = true)
    (hs : ClientStep s (.recv m false now) s' out) :
    s'.phase = .bound ∧ out = [] ∧ ∃ l', s'.lease = some l' ∧ s.LeaseOf m l' := by
  cases hs with
  | reacquire _ l' _ _ _ _ _ _ hl' _ => exact ⟨rfl, rfl, l', rfl, hl'⟩
  | ackBound _ _ _ hs' => rcases hp with h | h <;> rcases hs' with h' | h' <;>
      rw [h'] at h <;> cases h
  | ackCheck _ _ _ _ hs' => rcases hp with h | h <;> rcases hs' with h' | h' <;>
      rw [h'] at h <;> cases h
  | checkDiscard _ _ _ hs' => rcases hp with h | h <;> rcases hs' with h' | h' <;>
      rw [h'] at h <;> cases h
  | collect _ _ _ hs' _ _ => rcases hp with h | h <;> rw [hs'] at h <;> cases h
  | selectingDiscard _ _ _ hs' _ => rcases hp with h | h <;> rw [hs'] at h <;> cases h
  | nak _ _ _ _ _ hn => rw [ha] at hn; cases hn
  | discard _ _ _ hd =>
    rcases hd with h | h | h | h | ⟨_, hn⟩ | ⟨h, _⟩
    all_goals first
      | (rcases hp with h' | h' <;> rw [h'] at h <;> cases h)
      | exact absurd ⟨hm, Or.inl ha⟩ hn
  | unusableAck _ _ _ _ _ _ hn => exact absurd ⟨l, hl⟩ hn
  | informAck _ _ _ hs' _ _ => rcases hp with h | h <;> rw [hs'] at h <;> cases h
  | expiredAck _ _ l' _ _ _ hl' hx' =>
    have e1 := hl.1.2.2.2.1
    have e2 := hl'.1.2.2.2.1
    have hsame : l.expiry = l'.expiry := by
      revert e1 e2
      cases m.durationOpt 51 with
      | none => intro e; exact e.elim
      | some d => cases d <;> intro e1 e2 <;> simp_all
    rw [hsame, hx'] at hx
    cases hx

/-- Once the lease's expiry has come, a correct step from a state that uses
the address stops using it: it goes to INIT, drops the lease and sends nothing
(§3.7: "the client must immediately discontinue use of the previous network
address"; §4.4.5). -/
theorem expiry_ends_use {htype : UInt8} {hw : Bytes} {known : Option IPv4}
    {s s' : ClientState} {e : ClientEvent} {out : List (ClientSend × Message × Bytes × Dest)}
    {l : Lease} {x : Nat} (h : ClientStepOk htype hw known s e s' out)
    (hu : s.usesAddress = true) (hl : s.lease = some l) (hx : l.expiry = some x)
    (ht : x ≤ e.time) : s'.phase = .init ∧ s'.lease = none ∧ out = [] := by
  obtain ⟨hs, _, hexp, _⟩ := h
  have he := hexp l x hu hl hx ht
  rw [he] at hs
  generalize hout : out.map (fun x => (x.1, x.2.1)) = o at hs
  cases hs with
  | expire =>
    refine ⟨rfl, rfl, ?_⟩
    exact List.map_eq_nil_iff.1 hout
  | checkExpire _ _ hp =>
    rcases hp with hp | hp <;> simp [ClientState.usesAddress, hp] at hu

/-! ### The premises hold -/

/-- A client in REQUESTING that sent its DHCPDISCOVER at time 0 and chose the
offer of 192.0.2.10 from server 192.0.2.1. -/
def exRequesting : ClientState := {
  phase := .requesting
  xid := 0x12345678
  sentAt := 0
  processStartedAt := 0
  discoverSecs := 0
  discoverDst := limitedBroadcast
  offers := []
  chosen := some { Examples.discoverMessage with op := .bootReply, yiaddr := 0xC000020A }
  lease := none
  remembered := none
  informAddr := none
  unicastLeft := 0
  lastDst := limitedBroadcast
  broadcastTried := true
  clientId := none
  htype := 1
  hw := [2, 0, 0, 0, 0, 1]
  noReuse := [] }

/-- The server's DHCPACK: 192.0.2.10 for one hour (3600 s), from server
192.0.2.1. -/
def exAck : Message :=
  { Examples.discoverMessage with
    op := .bootReply, yiaddr := 0xC000020A,
    opts := collect [(53, [5]), (54, [192, 0, 2, 1]), (51, [0, 0, 14, 16])] }

/-- The lease the client records: expiry at 3,600,000 ms, T1 and T2 at the
RFC 2131 §4.4.5 defaults (0.5 and 0.875 of the lease). -/
def exLease : Lease :=
  { addr := 0xC000020A, server := 0xC0000201, t1 := some 1800000, t2 := some 3150000,
    expiry := some 3600000 }

theorem exAck_opt61 : exAck.opts 61 = none := by decide +kernel

theorem exAck_lease51 : exAck.durationOpt 51 = some (.seconds 3600) := by decide +kernel

theorem exAck_t1 : exAck.durationOpt 58 = none := by decide +kernel

theorem exAck_t2 : exAck.durationOpt 59 = none := by decide +kernel

theorem exAck_matches : exRequesting.matches exAck := by
  refine ⟨rfl, rfl, ?_⟩
  show match exAck.opts 61 with
    | some id => exRequesting.clientId = some id
    | none => exAck.htype = exRequesting.htype ∧ exAck.hwAddr = exRequesting.hw
  rw [exAck_opt61]
  exact ⟨rfl, by decide +kernel⟩

theorem exAck_lease : exRequesting.LeaseOf exAck exLease := by
  refine ⟨(leaseFromWithMin_zero_iff _ _ _).mpr ⟨rfl, by decide +kernel, by decide +kernel, ?_,
    leaseTimers_of_ordered exAck_lease51 exAck_t1 exAck_t2 (fun h => by cases h)
      (Or.inl ⟨rfl, rfl⟩), by decide +kernel⟩, rfl⟩
  rw [exAck_lease51]; rfl

/-- The premise of `usable_ack_binds` holds, and the client does take the step
to BOUND. -/
theorem usable_ack_binds_premise :
    exRequesting.phase = .requesting ∧ exRequesting.matches exAck ∧
      exAck.msgType = some .ack ∧ exRequesting.LeaseOf exAck exLease ∧
      ltT (some 1000) exLease.expiry = true ∧
      ∃ s' out, ClientStep exRequesting (.recv exAck false 1000) s' out ∧ s'.phase = .bound :=
  ⟨rfl, exAck_matches, by decide +kernel, exAck_lease, rfl,
    _, _, .ackBound _ _ 1000 exLease (Or.inl rfl) exAck_matches (by decide +kernel) exAck_lease
      rfl (fun h => by cases h), rfl⟩

/-- The bound client after the DHCPACK. -/
def exBound : ClientState :=
  { exRequesting with phase := .bound, lease := some exLease, remembered := some exLease }

/-- The premise of `expiry_ends_use` holds: the bound client at its lease's
expiry takes the step that stops using the address, and that step is correct. -/
theorem expiry_ends_use_premise :
    exBound.usesAddress = true ∧ exBound.lease = some exLease ∧
      exLease.expiry = some 3600000 ∧
      ClientStepOk 1 [2, 0, 0, 0, 0, 1] none exBound (.expire 3600000)
        { exBound with phase := .init, lease := none, remembered := none, chosen := none } [] := by
  refine ⟨rfl, rfl, rfl, ⟨.expire exBound exLease 3600000 (Or.inl rfl) rfl rfl, ⟨rfl, rfl⟩,
    ?_, ?_, fun _ h => by cases h⟩⟩
  · intro _ _ _ _ _ _; rfl
  · refine ⟨fun l t _ hl hx ht h => ?_, fun _ _ hp => by cases hp⟩
    simp only [exBound, Option.some.injEq] at hl
    subst hl
    simp [ltT, exLease, ClientEvent.time] at hx

/-- §4.4.5, after the fallback to the defaults (`LeaseTimers`): whatever T1
and T2 a server sends, the client's never pass its lease's expiry. -/
theorem leaseFrom_timers_within {sentAt : Nat} {ack : Message} {l : Lease} {e : Nat}
    (h : LeaseFrom sentAt ack l) (he : l.expiry = some e) :
    (∀ x, l.t1 = some x → x ≤ e) ∧ (∀ x, l.t2 = some x → x ≤ e) := by
  obtain ⟨-, -, -, -, ⟨d, -, -, -, hord⟩, -⟩ := h
  rcases hord with hok | ⟨-, h1, h2⟩
  · unfold LeaseTimesOk at hok
    rw [he] at hok
    rcases hok with ⟨h12, h2e⟩ | ⟨hn, -, -⟩
    · constructor
      · intro x hx
        rw [hx] at h12
        cases ht2 : l.t2 with
        | none => rw [ht2] at h2e; simp [ltT] at h2e
        | some y =>
          rw [ht2] at h12 h2e
          simp only [ltT, decide_eq_true_eq] at h12 h2e
          omega
      · intro x hx
        rw [hx] at h2e
        simp only [ltT, decide_eq_true_eq] at h2e
        omega
    · cases hn
  · rw [he] at h1 h2
    exact ⟨fun x hx => by rw [h1] at hx; cases hx; exact Nat.le_refl _,
      fun x hx => by rw [h2] at hx; cases hx; exact Nat.le_refl _⟩

#print axioms clientInv_reach
#print axioms leaseFrom_timers_within
#print axioms recv_total
#print axioms recv_inUse_total
#print axioms reach_recv_total
#print axioms silent_boot_fails
#print axioms select_sends
#print axioms renew_sends
#print axioms rebind_sends
#print axioms retransmit_sends
#print axioms usable_ack_binds
#print axioms usable_ack_renews
#print axioms expiry_ends_use
#print axioms usable_ack_binds_premise
#print axioms expiry_ends_use_premise

end Dhcp
