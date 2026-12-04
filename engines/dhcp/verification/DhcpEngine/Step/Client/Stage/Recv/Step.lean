import DhcpEngine.Step.Client.Stage.Recv.Noop

/-! # The receive steps that collect an offer, finish an INFORM, or restart

Each theorem takes what the code did on a received message, read forward
from its `ok` result (the `*_frame` lemmas), and the spec premises the
message meets, and gives `StageConcl` for the receive stage through
`recv_round`:

* `recv_collect`: SELECTING keeps a selectable DHCPOFFER
  (`Dhcp.ClientStep.collect`);
* `recv_inform`: INFORMING takes a DHCPACK (`Dhcp.ClientStep.informAck`);
* `recv_restart`: a DHCPNAK (`Dhcp.ClientStep.nak`) or a DHCPACK whose lease
  has already ended (`Dhcp.ClientStep.expiredAck`) sends the client back to
  INIT.

`Pre` gathers the facts every receive stage starts from. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

theorem take_set_succ {α : Type} : ∀ (l : List α) (n : Nat) (x : α), n < l.length →
    (l.set n x).take (n + 1) = l.take n ++ [x]
  | _ :: _, 0, _, _ => rfl
  | a :: l, n + 1, x, h => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
    rw [take_set_succ l n x (by simp at h; omega)]

theorem filterMap_notSend {B : Type} (ns : List (Output B)) (h : ∀ o ∈ ns, NotSend o) :
    ns.filterMap (fun o => match o with | .Send s => some s | _ => none) = [] := by
  induction ns with
  | nil => rfl
  | cons o ns ih =>
    have ho := h o (List.mem_cons_self ..)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases o with
    | Send s => exact absurd ho id
    | _ => simpa using ih'

section Step

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- Outputs that are not messages to send leave no send in the stage. -/
theorem queue_after (c c₁ : Client B M V D W S OFFERS OUT) (ns : List (Output B))
    (hq : QueueProofs.Holds c₁.outputs (itemsOf c.outputs ++ ns)) (hns : ∀ o ∈ ns, NotSend o) :
    sendsIn c c₁ = [] ∧ itemsOf c₁.outputs = itemsOf c.outputs ++ ns := by
  have hi := items_of_holds c₁.outputs _ hq
  refine ⟨?_, hi⟩
  unfold sendsIn
  rw [hi, List.drop_left]
  exact filterMap_notSend ns hns

theorem unchecked_le (c : Client B M V D W S OFFERS OUT) : unchecked c ≤ 3 := by
  unfold unchecked
  split
  · omega
  · split <;> omega

/-- `Client.room`: room for six outputs, and in SELECTING for an offer. -/
theorem room_facts (c : Client B M V D W S OFFERS OUT) (hq : QueueProofs.Holds c.outputs (itemsOf c.outputs))
    (h : Client.room asRef cl inst c = ok true) :
    (itemsOf c.outputs).length + 6 ≤ OUT.val ∧ Client.output_room asRef cl inst c = ok true ∧
      (c.phase = .Selecting → c.offer_count.val < OFFERS.val) := by
  unfold Client.room at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    have hor := hb
    unfold Client.output_room at hb
    by_cases hge : OUT ≥ 6#usize
    · simp only [hge, ↓reduceIte] at hb
      obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec c.outputs _ hq
      rw [hn, bind_ok] at hb
      obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.sub_spec (x := OUT) (y := 6#usize) (by scalar_tac))
      rw [hr, bind_ok] at hb
      have hle : n ≤ r := by simpa using hb
      have hle' := (UScalar.le_equiv _ _).1 hle
      have h6 : (6#usize).val = 6 := rfl
      have hge' := (UScalar.le_equiv _ _).1 hge
      refine ⟨by omega, hor, fun hp => ?_⟩
      rw [hp] at h
      have := (UScalar.lt_equiv _ _).1 (by simpa using h)
      exact this
    · simp [hge] at hb

/-- What every receive stage starts from: the invariant, a client that is
not stopped and whose pump settled with room for six outputs (so no timer
is due), and a message `Received::new` built. -/
structure Pre (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B) : Prop where
  inv : Inv asRef inst EInst config vals entropy c g T
  stop : c.phase ≠ .Stopped
  lease : ∀ l, c.lease = some l → rch c.now l.expires = false ∧
    (c.phase = .Bound → rch c.now l.t1 = false) ∧ (c.phase = .Renewing → rch c.now l.t2 = false)
  cand : ∀ l, c.candidate = some l → rch c.now l.expires = false
  next : c.candidate = none → retryOf c ≠ none → rch c.now c.next_at = false
  room : (itemsOf c.outputs).length + 6 ≤ OUT.val
  built : Built asRef m

theorem Pre.nonempty {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M V D W S OFFERS OUT} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))} {m : Received B}
    (h : Pre asRef inst EInst config vals entropy c g T m) : T ≠ [] :=
  fun hT => h.stop (h.inv.start hT).1

/-- SELECTING keeps a selectable DHCPOFFER of the outstanding DHCPDISCOVER. -/
theorem recv_collect {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B)
    (i : dhcp.Index) (scr : S) (server : U32) (acc : Bool) (k : Usize)
    (a : Std.Array (Option (Offer B)) OFFERS) (ch : Option U64)
    (hpre : Pre asRef inst EInst config vals entropy c g T m) (hfl : Floor inst scr)
    (hp : c.phase = .Selecting) (hcount : c.offer_count.val < OFFERS.val)
    (hm : (stateOf asRef inst c g).matches (msgOf asRef m))
    (hsel : Dhcp.selectableOffer (msgOf asRef m))
    (hxid : m.reading.header.xid = c.xid)
    (hsrv : (msgOf asRef m).serverId = some (ofU32 server))
    (hmx : (msgOf asRef m).xid = ofU32 m.reading.header.xid)
    (hmy : (msgOf asRef m).yiaddr = ofU32 m.reading.header.yiaddr)
    (hk : k.val = c.offer_count.val + 1)
    (ha : a.val = c.offers.val.set c.offer_count.val (some { message := m, server, acceptable := acc })) :
    StageConcl asRef inst EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val),
          { reread c i scr with choose_at := ch, offer_count := k, offers := a }⟩ ∧
      Grow c { reread c i scr with choose_at := ch, offer_count := k, offers := a } ∧
      Settles asRef cl inst EInst entropy 3 { reread c i scr with choose_at := ch, offer_count := k, offers := a } := by
  set c₁ : Client B M V D W S OFFERS OUT :=
    { reread c i scr with choose_at := ch, offer_count := k, offers := a } with hc₁
  have hinv := hpre.inv
  set s := stateOf asRef inst c g with hs
  set msg := msgOf asRef m with hmsg
  have hlen : c.offer_count.val < c.offers.val.length := by
    rw [c.offers.property]; exact hcount
  have hoffers : offersOf asRef c₁ = offersOf asRef c ++ [msg] := by
    unfold offersOf
    show ((a.val.take k.val).filterMap id).map _ = _
    rw [ha, hk, take_set_succ _ _ _ hlen, List.filterMap_append, List.map_append]
    rfl
  have hg : ghostNext g s (.recv msg false c.now.val) c₁ [] = g := by
    apply ghost_recv_keep
    rintro ⟨h1, -, -⟩
    rw [hs] at h1
    simp only [stateOf, hp, phaseOf] at h1
    cases h1
  have hst : stateOf asRef inst c₁ g = { s with offers := s.offers ++ [msg] } := by
    rw [hs]
    unfold stateOf
    rw [hoffers]
    rfl
  have hwait : (stateOf asRef inst c₁ g).retryWaiting = s.retryWaiting := by
    rw [hst]; rfl
  have hshape : Shape asRef c₁ :=
    { hinv.shape with
      offer_count_le := by show k.val ≤ OFFERS.val; omega
      reboot_offers := fun h => by rw [show c₁.phase = c.phase from rfl, hp] at h; cases h
      lease_clean := fun h => by
        rw [show c₁.phase = c.phase from rfl, hp] at h; cases h
      stopped_clean := fun h => by rw [show c₁.phase = c.phase from rfl, hp] at h; cases h
      offer_rows := by
        intro _ j hj
        show ∃ o, a.val[j]? = some (some o) ∧ _
        rw [ha]
        by_cases hjc : j = c.offer_count.val
        · subst hjc
          refine ⟨{ message := m, server, acceptable := acc }, ?_, ⟨hpre.built, ?_, ?_, ?_⟩, hsel, hxid⟩
          · simp [List.getElem?_set_self hlen]
          · exact hmx
          · exact hmy
          · exact hsrv
        · have hj' : j < c.offer_count.val := by
            have : j < k.val := hj
            omega
          rw [List.getElem?_set_ne (Ne.symm hjc)]
          exact hinv.shape.offer_rows hp j hj' }
  refine ⟨?_, ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
    settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩
  apply recv_round asRef inst EInst config vals entropy g T c c₁ msg hinv hpre.nonempty
  · simp [sendsIn, c₁]
  · rfl
  · rw [hg, hst]
    exact Dhcp.ClientStep.collect s msg false c.now.val (by simp [hs, stateOf, hp, phaseOf]) hm hsel
  · exact quiet_expiry asRef inst c g _ rfl (fun l hl => (hpre.lease l hl).1)
  · exact quiet_timers asRef inst c g _ _ rfl (fun l hl => (hpre.lease l hl).2)
  · exact quiet_deadline asRef inst EInst c g T hinv hpre.next
  · rw [hg, hwait]
    intro hw
    exact ⟨hw, rfl, (state_waiting asRef inst c g hw).1, rfl⟩
  · rfl
  · exact hinv.config_eq
  · exact hinv.values
  · exact hinv.queue
  · exact hinv.queue_room
  · exact hshape
  · exact hfl
  · rw [hg]; exact hinv.no_reuse
  · rw [hg]; exact hinv.tried

end Step

end DhcpClientRecv
