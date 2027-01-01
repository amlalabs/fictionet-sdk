import DhcpEngine.Lemmas.Client.Stage.Recv.Pre

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers
open DhcpAddress (num)

section Step

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- SELECTING keeps a selectable DHCPOFFER of the outstanding DHCPDISCOVER. -/
theorem recv_collect {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (m : Received B)
    (i : dhcp.Index) (scr : S)
    (server : core.net.ip_addr.Ipv4Addr) (k : Usize)
    (a : O) (ch : Option U64) (o : Offer B)
    (hpre : Pre (OUT := OUT) asRef inst EInst config vals entropy c g T m) (hfl : Floor inst scr)
    (hp : c.phase = .Selecting) (hcount : c.offer_count.val < (rowsOf inst c.offers).length)
    (hm : (stateOf asRef inst c g).matches (msgOf asRef m))
    (hsel : Dhcp.selectableOffer (msgOf asRef m))
    (hxid : m.reading.header.xid = c.xid)
    (hsrv : (msgOf asRef m).serverId = some (ofU32 (num server)))
    (hmx : (msgOf asRef m).xid = ofU32 m.reading.header.xid)
    (hmy : (msgOf asRef m).yiaddr = ofU32 m.reading.header.yiaddr)
    (hk : k.val = c.offer_count.val + 1) (hom : o.message = m) (hos : o.server = server)
    (ha : rowsOf inst a = (rowsOf inst c.offers).set c.offer_count.val (some o))
    (later : ∀ t, ch = some t → c.now.val ≤ t.val) :
    StageConcl asRef inst OUT EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val),
          { reread c i scr with choose_at := ch, offer_count := k, offers := a }⟩ ∧
      Grow c { reread c i scr with choose_at := ch, offer_count := k, offers := a } ∧
      Settles asRef cl inst EInst entropy 3 { reread c i scr with choose_at := ch, offer_count := k, offers := a } := by
  set c₁ : Client B M O Q V W S :=
    { reread c i scr with choose_at := ch, offer_count := k, offers := a } with hc₁
  have hinv := hpre.inv
  set s := stateOf asRef inst c g with hs
  set msg := msgOf asRef m with hmsg
  have hsp : s.phase = .selecting := by simp [hs, stateOf, hp, phaseOf]
  have hg : ghostNext g s (.recv msg false c.now.val) c₁ [] =
      { g with offers := g.offers ++ [msg] } := by
    simp only [ghostNext, List.filter_nil, List.getLast?_nil, hsp, hm, hsel, and_self,
      reduceCtorEq, false_and, ↓reduceIte]
  have hst : stateOf asRef inst c₁ { g with offers := g.offers ++ [msg] } =
      { s with offers := s.offers ++ [msg] } := by
    simp only [hs, hc₁, stateOf, hp, holdsOffers, ↓reduceIte]
    rfl
  have hwait : (stateOf asRef inst c₁ { g with offers := g.offers ++ [msg] }).retryWaiting = s.retryWaiting := by
    rw [hst]; rfl
  have hshape : Shape asRef inst c₁ :=
    DhcpClientInvFrame.shape_frame asRef inst hinv.shape
      [.index, .scratch, .chooseAt, .offerCount, .offers]
      (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
      (by
        intro sf hsf
        cases sf with
        | rebootOffers => intro h; rw [show c₁.phase = c.phase from rfl, hp] at h; cases h
        | leaseClean => intro h; rw [show c₁.phase = c.phase from rfl, hp] at h; cases h
        | stoppedClean => intro h; rw [show c₁.phase = c.phase from rfl, hp] at h; cases h
        | offerRows =>
          intro _ j hj
          show ∃ o, (rowsOf inst a)[j]? = some (some o) ∧ _
          rw [ha]
          by_cases hjc : j = c.offer_count.val
          · subst hjc
            refine ⟨o, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
            · simp [List.getElem?_set_self hcount]
            · rw [hom]; exact hpre.built
            · rw [hom]; exact hmx
            · rw [hom]; exact hmy
            · rw [hom, hos]; exact hsrv
            · rw [hom]; exact hsel
            · rw [hom]; exact hxid
          · have hj' : j < c.offer_count.val := by
              have : j < k.val := hj
              omega
            rw [List.getElem?_set_ne (Ne.symm hjc)]
            exact hinv.shape.offer_rows hp j hj'
        | _ => exact absurd hsf (by decide))
  refine ⟨?_, ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
    settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩
  apply recv_round asRef inst EInst config vals entropy g T c c₁ msg hinv hpre.nonempty
  · simp [sendsIn, c₁]
  · rfl
  · rw [hg, hst]
    exact Dhcp.ClientStep.collect s msg false c.now.val hsp hm hsel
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
  · rw [hg]
    intro _ j hj x hx
    replace hx : ((rowsOf inst c.offers).set c.offer_count.val (some o))[j]? = some (some x) := ha ▸ hx
    by_cases hjc : j = c.offer_count.val
    · rw [hjc, List.getElem?_set_self hcount] at hx
      obtain rfl := Option.some.inj (Option.some.inj hx)
      exact List.mem_append_right _ (by rw [hom]; exact List.mem_singleton.2 rfl)
    · rw [List.getElem?_set_ne (Ne.symm hjc)] at hx
      have hj' : j < k.val := hj
      exact List.mem_append_left _ (hinv.collected hp j (by omega) x hx)
  · exact ⟨by simp [c₁, hp], fun _ t next => ⟨by dsimp only [c₁]; omega, later t next⟩⟩

end Step

end DhcpClientRecv
