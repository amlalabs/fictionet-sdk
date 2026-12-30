import DhcpEngine.Lemmas.Server.Owns
import DhcpEngine.Lemmas.Server.ShouldR
import DhcpEngine.Lemmas.Server.Table
import DhcpEngine.Lemmas.Server.Count
import DhcpEngine.Lemmas.Server.CommitR
import DhcpEngine.Effect.Server.Notice.Release
import DhcpEngine.Effect.Server.Notice.Decline

/-! # DHCPDECLINE and DHCPRELEASE against the RFC

`decline_contract` and `release_contract`: the translated
`Server::decline` and `Server::release` (`crates/engines/dhcp/src/server/notice.rs`)
make, from every invariant state, steps the `.decline` and `.release` cases
of `Dhcp.ServerStep` (`rfc/dhcp/DhcpBehavior.lean`) allow, with no reply,
and keep the invariant.

Both answer only a message whose option 54 names one of the server's
addresses (`named` is `selfOf`, RFC 2131 sections 4.1 and 4.3.3). The
client's binding is the row `client_row` finds: the client's key on the
pool of its network (`netOf`), which is the spec's scoped key
`cfg.key m rx` (`client_row_spec`); a client identifier longer than a key
keeps is no row's (`binding_none_long`).

A DHCPDECLINE of an address no pool leases is refused, changing nothing,
when the rows for such addresses are all in use (`MsgRefusal`); every other
DHCPDECLINE naming this server finds a row to mark (`room_inside`,
`room_outside`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTable
open DhcpAddress (num)

namespace DhcpServerNotice

variable {M B O D Pl J : Type}

/-! ## Steps that change nothing -/

/-- The message types the methods are called on. -/
theorem msg_kind {r : server.request.Request} {m : Dhcp.Message} {j : List U8}
    (req : ReqOf r m j) :
    m.op = .bootRequest ↔ (DhcpDecode.typeOf r.kind).fromClient = true := by
  rw [← req.direction]

/-- A DHCPDECLINE that marks nothing: none names this server, or the address
it names is not the client's (`ServerDb.holds`). -/
theorem decline_step_same (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat)
    (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (m : Dhcp.Message) (hop : m.op = .bootRequest)
    (ht : m.msgType = some .decline)
    (h : (∀ sid, m.serverId = some sid → ¬ self sid) ∨
      ¬ ∃ a, m.requestedIp = some a ∧ db.holds now (cfg.key m rx) a) :
    Dhcp.ServerStep self cfg now rx db m none db := by
  unfold Dhcp.ServerStep
  rw [hop, ht]
  dsimp only
  refine ⟨rfl, ?_⟩
  cases hs : m.serverId with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some sid =>
    refine ⟨fun hself => ⟨fun hh => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
    rcases h with h | h
    · exact absurd hself (h sid hs)
    · exact absurd hh h

/-- A DHCPRELEASE that releases nothing: none names this server, or the
client has no binding of 'ciaddr'. -/
theorem release_step_same (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat)
    (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (m : Dhcp.Message) (hop : m.op = .bootRequest)
    (ht : m.msgType = some .release)
    (h : (∀ sid, m.serverId = some sid → ¬ self sid) ∨
      ∀ b, db.binding (cfg.key m rx) = some b → b.addr ≠ m.ciaddr) :
    Dhcp.ServerStep self cfg now rx db m none db := by
  unfold Dhcp.ServerStep
  rw [hop, ht]
  dsimp only
  refine ⟨rfl, ?_⟩
  cases hs : m.serverId with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some sid =>
    refine ⟨fun hself => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    refine ⟨rfl, rfl, ?_, fun _ _ => rfl⟩
    cases hb : db.binding (cfg.key m rx) with
    | none => rfl
    | some b =>
      have hne : b.addr ≠ m.ciaddr := by
        rcases h with h | h
        · exact absurd hself (h sid hs)
        · exact h b hb
      simp [hne]

/-- No reply. -/
theorem step_ok_of_step {self : Dhcp.IPv4 → Prop} {cfg : Dhcp.ServerConfig} {now : Nat}
    {rx : Dhcp.IPv4} {db db' : Dhcp.ServerDb} {m : Dhcp.Message}
    (h : Dhcp.ServerStep self cfg now rx db m none db') :
    Dhcp.ServerStepOk self cfg now rx db m none db' :=
  ⟨h, fun _ hx => by simp at hx⟩

/-- An unchanged state answers. -/
theorem answers_same {inst : server.Memory M B O D Pl J}
    {config : server.config.Config} {s : server.Server M B O D Pl J} {m : Dhcp.Message} {iface : U32}
    {o : server.Outcome} {out : Slice U8} (hinv : Inv inst config s) (hno : o ≠ .Refused)
    (ho : replyOf m o out = none)
    (hstep : Dhcp.ServerStep (selfOf config) (specCfg config) (nowOf s) (ip iface) (dbOf inst s) m
      none (dbOf inst s)) :
    Answers inst config s m iface o s out ∧ Holds inst config s m iface o s out :=
  ⟨⟨hinv, rfl, fun h => absurd h hno, fun _ => by rw [ho]; exact step_ok_of_step hstep⟩,
    DhcpServerShouldR.holds_none inst config s m iface o s out ho (fun _ h => h)⟩

/-- Row `j`'s state written back: the client's binding is released, every
other key's binding unchanged, and the invariant kept. -/
theorem release_row {inst : server.Memory M B O D Pl J}
    {config : server.config.Config} {s s' : server.Server M B O D Pl J}
    (hinv : Inv inst config s) {sb : Slice server.Binding} {back : Slice server.Binding → B}
    (hview : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings = sb.val)
    (hback : ∀ t : Slice server.Binding, t.val.length = sb.val.length →
      viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst (back t) = t.val)
    (hrows : rowsOf inst s = sb.val.take s.bindings_len.val) {j : Usize}
    (hj : j.val < (rowsOf inst s).length) {K : Dhcp.ClientKey}
    (hsc : scopedOf config.pools.val (rowsOf inst s)[j.val].pool (rowsOf inst s)[j.val].key = K)
    (hfirst : ∀ x ∈ (rowsOf inst s).take j.val, scopedOf config.pools.val x.pool x.key ≠ K)
    (h' : s'.arenas.bindings = back (sb.set j { sb.val[j.val]'(by
      rw [hrows] at hj; simp at hj; omega) with state := .Released }))
    (hl : s'.bindings_len = s.bindings_len) (hc : s'.config = s.config) :
    rowsOf inst s' = (rowsOf inst s).set j.val { (rowsOf inst s)[j.val] with state := .Released } ∧
    (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s'.arenas.bindings).length =
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings).length ∧
    (dbOf inst s').binding K = some { bindingOf (rowsOf inst s)[j.val] with released := true } ∧
    ∀ k', k' ≠ K → (dbOf inst s').binding k' = (dbOf inst s).binding k' := by
  have hget : (rowsOf inst s)[j.val] = sb.val[j.val]'(by rw [hrows] at hj; simp at hj; omega) := by
    simp [hrows]
  obtain ⟨hr, hlen⟩ := rowsOf_write hview hback j _ h' hl
  rw [← hget] at hr
  have hcfg : s.config = config := hinv.cfg
  have hset := bindingIn_set (pools := config.pools.val) hj (v := { (rowsOf inst s)[j.val] with
    state := .Released }) rfl (by rw [hsc]; exact hfirst)
  refine ⟨hr, hlen, ?_, ?_⟩
  · rw [dbOf_binding, hc, hcfg, hr, hset, ite_eq_left hsc.symm, bindingOf_released]
  · intro k' hk'
    rw [dbOf_binding, dbOf_binding, hc, hcfg, hr, hset, ite_eq_right (by rw [hsc]; exact hk')]

/-! ## DHCPRELEASE -/

/-- RFC 2131 section 4.3.4: the server named by option 54 marks the
client's lease of 'ciaddr' released; anything else is silent. -/
theorem release_contract (inst : server.Memory M B O D Pl J) :
    ReleaseContract inst := by
  intro config s r m iface out o s' hp hkind h
  have laws := hp.laws
  have hinv := hp.inv
  have req := hp.req
  have hkf := hp.key_facts
  have hop : m.op = .bootRequest := (msg_kind req).mpr (by rw [hkind]; rfl)
  have ht : m.msgType = some .release := by rw [req.type, hkind]; rfl
  have hsrv := req.serverId
  have hnamed := named_spec inst hinv r
  have hrun := (DhcpEffect.Server.release_effect inst s r iface o s').1 h
  have unnamed : server.notice.Server.named inst s r = ok false → server.Outcome.Silent = o ∧ s = s' := by
    intro hn
    cases hrun with
    | unnamed _ => exact ⟨rfl, rfl⟩
    | no_row hn' _ => cases DhcpServerEffect.ok_inj (hn.symm.trans hn')
    | other hn' _ _ _ _ _ => cases DhcpServerEffect.ok_inj (hn.symm.trans hn')
    | released hn' _ _ _ _ _ _ _ _ _ _ _ _ _ => cases DhcpServerEffect.ok_inj (hn.symm.trans hn')
  cases hsid : r.server_id with
  | Absent =>
    obtain ⟨rfl, rfl⟩ := unnamed (by simp only [hnamed, hsid])
    rw [hsid] at hsrv
    exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
      (Or.inl fun sid h => by simp [hsrv.2] at h))
  | Invalid =>
    obtain ⟨rfl, rfl⟩ := unnamed (by simp only [hnamed, hsid])
    rw [hsid] at hsrv
    exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
      (Or.inl fun sid h => by simp [hsrv.2] at h))
  | Valid sid =>
    rw [hsid] at hsrv
    have hms : m.serverId = some (ip sid) := hsrv.2
    by_cases hself : selfOf config (ip sid)
    swap
    · have hd : decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid) = false :=
        decide_eq_false hself
      obtain ⟨rfl, rfl⟩ := unnamed (by rw [hnamed, hsid]; exact congrArg ok hd)
      exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
        (Or.inl fun sid' h => by rw [hms] at h; cases h; exact hself))
    have hd : decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid) = true :=
      decide_eq_true hself
    have hn : server.notice.Server.named inst s r = ok true := by
      rw [hnamed, hsid]; exact congrArg ok hd
    obtain ⟨row, hrow, hrs⟩ := client_row_spec laws hinv req hkf iface
    cases row with
    | none =>
      obtain ⟨rfl, rfl⟩ : server.Outcome.Silent = o ∧ s = s' := by
        cases hrun with
        | unnamed hn' => cases DhcpServerEffect.ok_inj (hn.symm.trans hn')
        | no_row _ _ => exact ⟨rfl, rfl⟩
        | other _ _ hrow' _ _ _ => cases DhcpServerEffect.ok_inj (hrow.symm.trans hrow')
        | released _ _ hrow' _ _ _ _ _ _ _ _ _ _ _ => cases DhcpServerEffect.ok_inj (hrow.symm.trans hrow')
      exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
        (Or.inr fun b hb => by rw [hrs] at hb; cases hb))
    | some j =>
      obtain ⟨hj, hsc, hfirst, hdb⟩ := hrs
      obtain ⟨bv⟩ := bindings_view laws hinv
      have hsb := bv.as_ref
      have hmut := bv.as_mut
      have hview := bv.view
      have hback := bv.back_view
      have hrows := bv.rows
      have hlen := bv.len_le
      set sb := bv.slice
      set back := bv.back
      have hjs : j.val < sb.val.length := by rw [hrows] at hj; simp at hj; omega
      have hget : (rowsOf inst s)[j.val] = sb.val[j.val] := by simp [hrows]
      have hrd := row_eq s hsb j hjs
      by_cases ha : num sb.val[j.val].address = r.header.ciaddr
      swap
      · obtain ⟨rfl, rfl⟩ : server.Outcome.Silent = o ∧ s = s' := by
          cases hrun with
          | unnamed hn' => cases DhcpServerEffect.ok_inj (hn.symm.trans hn')
          | no_row _ hrow' => cases DhcpServerEffect.ok_inj (hrow.symm.trans hrow')
          | other _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
          | released _ j' hrow' lease hl hsame _ _ _ _ _ _ _ _ _ _ =>
            obtain rfl : j = j' := Option.some.inj (DhcpServerEffect.ok_inj (hrow.symm.trans hrow'))
            obtain rfl : sb.val[j.val] = lease := DhcpServerEffect.ok_inj (hrd.symm.trans hl)
            exact absurd hsame ha
        refine answers_same hinv (fun h => by cases h) (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
          (Or.inr fun b hb => ?_))
        rw [hdb] at hb
        cases hb
        rw [req.ciaddr, hget]
        exact fun he => ha (ip_inj.mp he)
      obtain ⟨sb0, back0, hsb0, hmut0, hback0⟩ := laws.bindings s.arenas.bindings
      rw [hsb] at hsb0; cases DhcpServerEffect.ok_inj hsb0
      rw [hmut] at hmut0
      obtain ⟨-, hbeq⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj hmut0)
      subst hbeq
      have hjb : j.val < s.bindings_len.val := by
        rw [hrows, List.length_take] at hj; omega
      obtain ⟨p', hunm, hpg', hpc'⟩ := DhcpServerPlacesCommit.release_places_inv inst laws s j sb
        back hjb hlen hsb hback0 hinv.placesGeom hinv.placesCounts
      obtain ⟨⟨d, ib⟩, hidx, hd, hib⟩ := ok_of_spec (Slice.index_mut_usize_spec sb j hjs)
      obtain ⟨s1, hf, rfl, rfl⟩ : ∃ s1, server.acknowledge.Server.forget_offer inst
          { s with arenas := { s.arenas with
              bindings := back (ib { d with state := .Released }), places := p' } }
          sb.val[j.val].key = ok s1 ∧ server.Outcome.Released (DhcpAddress.addr r.header.ciaddr) =
            o ∧ s1 = s' := by
        cases hrun with
        | unnamed hn' => cases DhcpServerEffect.ok_inj (hn.symm.trans hn')
        | no_row _ hrow' => cases DhcpServerEffect.ok_inj (hrow.symm.trans hrow')
        | other _ j' hrow' lease hl hdiff =>
          obtain rfl : j = j' := Option.some.inj (DhcpServerEffect.ok_inj (hrow.symm.trans hrow'))
          obtain rfl : sb.val[j.val] = lease := DhcpServerEffect.ok_inj (hrd.symm.trans hl)
          exact absurd ha hdiff
        | released _ j' hrow' lease hl _ s0 hunm' sb' back' hmut' b put hidx' s1 hf =>
          obtain rfl : j = j' := Option.some.inj (DhcpServerEffect.ok_inj (hrow.symm.trans hrow'))
          obtain rfl : sb.val[j.val] = lease := DhcpServerEffect.ok_inj (hrd.symm.trans hl)
          obtain rfl : { s with arenas := { s.arenas with places := p' } } = s0 :=
            DhcpServerEffect.ok_inj (hunm.symm.trans hunm')
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (hmut.symm.trans hmut'))
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (hidx.symm.trans hidx'))
          exact ⟨_, hf, rfl, rfl⟩
      subst hd; subst hib
      obtain ⟨hr, hvlen, hK, hother⟩ := release_row (s' := { s with arenas :=
        { s.arenas with
            bindings := back (sb.set j { sb.val[j.val] with state := .Released }),
            places := p' } })
        hinv hview hback hrows hj hsc hfirst rfl rfl rfl
      have hinv' : Inv inst config { s with arenas :=
          { s.arenas with
              bindings := back (sb.set j { sb.val[j.val] with state := .Released }),
              places := p' } } :=
        inv_update hinv rfl rfl (Or.inr ⟨j.val, hj, .Released, hr⟩)
          (by rw [hvlen]; exact hinv.blen) rfl hinv.olen (Or.inl rfl) hinv.dlen rfl rfl rfl rfl
          hinv.outsideRows hpg' hpc'
      -- The client's held offers go (`forget_offer`): no lease changes, the
      -- invariant holds, and every offer left was held before.
      have hI : Inv inst s.config { s with arenas :=
          { s.arenas with
              bindings := back (sb.set j { sb.val[j.val] with state := .Released }),
              places := p' } } := by
        have h0 := hinv'
        rw [← hinv.cfg] at h0
        exact h0
      have hkey : sb.val[j.val].key.length.val ≤ 255 := by
        rw [← hget]; exact (hinv.rows _ (List.getElem_mem hj)).key
      obtain ⟨hinv1, hnow1, hb1, ⟨hu1, hd1⟩⟩ :=
        DhcpServerCommitR.forget_inv inst laws _ s1 hI _ hkey hf
      have hoff : ∀ x ∈ offersOf inst s1, x ∈ offersOf inst s := by
        have hoffers :=
          (DhcpServerRequestB.forget_offer_spec inst laws _ hinv'.olen
            (fun o ho => (hinv'.offers o ho).key) hinv'.placesGeom hinv'.placesCounts _ hkey s1 hf).offers_eq
        intro x hx
        rw [hoffers] at hx
        exact List.mem_of_mem_filter hx
      have hinvs1 : Inv inst config s1 := by rw [← hinv.cfg]; exact hinv1
      refine ⟨⟨hinvs1, hnow1, (fun h => by cases h), fun _ => step_ok_of_step ?_⟩,
        DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl hoff⟩
      unfold Dhcp.ServerStep
      rw [hop, ht, hms]
      dsimp only
      refine ⟨rfl, fun _ => ⟨by rw [hu1]; rfl, by rw [hd1]; rfl, ?_,
        fun k' hk' => by rw [hb1]; exact hother k' hk'⟩, fun hn => absurd hself hn⟩
      rw [hb1, hdb]
      dsimp only
      have haddr : (bindingOf (rowsOf inst s)[j.val]).addr = m.ciaddr := by
        rw [req.ciaddr, hget]; simp [bindingOf, ha]
      split
      · exact Or.inr hK
      · rename_i hc; exact absurd haddr hc

/-! ## DHCPDECLINE -/

theorem valid_spec (x : server.request.Address) :
    server.request.Address.valid x =
      ok (match x with
        | .Valid a => some a
        | _ => none) := by
  cases x <;> rfl

/-- The declined rows in use after the declined arena is written back. -/
theorem declinedOf_write {inst : server.Memory M B O D Pl J}
    {s' : server.Server M B O D Pl J} {sd : Slice server.Declined} {back : Slice server.Declined → D}
    (hback : ∀ t : Slice server.Declined, t.val.length = sd.val.length →
      viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst (back t) = t.val)
    {t : Slice server.Declined} (ht : t.val.length = sd.val.length)
    (h' : s'.arenas.declined = back t) :
    declinedOf inst s' = t.val.take s'.declined_len.val ∧
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s'.arenas.declined).length =
        sd.val.length := by
  unfold declinedOf
  rw [h', hback t ht]
  exact ⟨rfl, ht⟩

/-- Marking `a` keeps the rows outside the pools at most `max` when `a` is
inside them, already had a row, or fewer than `max` were. -/
theorem marked_count {old new : List server.Declined} {a : U32} {t : U64}
    (pools : List server.config.Pool) (max : Nat) (hm : Marked old new a t)
    (h : old.countP (fun d => outside pools (ip (num d.address))) ≤ max)
    (hroom : outside pools (ip a) = false ∨ (∃ d ∈ old, num d.address = a) ∨
      old.countP (fun d => outside pools (ip (num d.address))) < max) :
    new.countP (fun d => outside pools (ip (num d.address))) ≤ max := by
  rcases hm with ⟨i, hi, -, ⟨-, hn⟩⟩ | ⟨hnone, e, he, hn⟩
  · have hmap : new.map (fun d => d.address) = old.map (fun d => d.address) := by
      rw [hn, List.map_set]
      have : ({ old[i] with at_s := t } : server.Declined).address =
          (old.map (fun d => d.address))[i]'(by simpa using hi) := by simp
      rw [this, List.set_getElem_self]
    have e : ∀ l : List server.Declined, l.countP (fun d => outside pools (ip (num d.address))) =
        (l.map (fun d => d.address)).countP (fun x => outside pools (ip (num x))) := by
      intro l; rw [List.countP_map]; rfl
    rw [e, hmap, ← e]
    exact h
  · rw [hn, List.countP_append]
    rcases hroom with hr | ⟨d, hd, hda⟩ | hr
    · simp [hr, he.address]; exact h
    · exact absurd hda (hnone d hd)
    · have : List.countP (fun d => outside pools (ip (num d.address)))
          [e] ≤ 1 := by
        simp only [List.countP_singleton]; split <;> omega
      omega

/-- RFC 2131 section 4.3.3: the server named by option 54 marks the
requested address not available, at the current second, and the client's
binding of that address ends; refused, changing nothing, for an address no
pool leases when the rows for such addresses are all in use; anything else
is silent. -/
theorem decline_contract (inst : server.Memory M B O D Pl J) :
    DeclineContract inst := by
  intro config s r m iface out o s' hp hkind h
  have laws := hp.laws
  have hinv := hp.inv
  have req := hp.req
  have hkf := hp.key_facts
  have hop : m.op = .bootRequest := (msg_kind req).mpr (by rw [hkind]; rfl)
  have ht : m.msgType = some .decline := by rw [req.type, hkind]; rfl
  have hsrv := req.serverId
  have hreq := req.requested
  cases hsid : r.server_id with
  | Absent =>
    have hn : server.notice.Server.named inst s r = ok false := by
      rw [named_spec inst hinv r, hsid]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (h.symm.trans ((DhcpEffect.Server.decline_effect inst s r iface _ _).mpr
              (.unnamed hn))))
    rw [hsid] at hsrv
    exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
      (Or.inl fun sid h => by simp [hsrv.2] at h))
  | Invalid =>
    have hn : server.notice.Server.named inst s r = ok false := by
      rw [named_spec inst hinv r, hsid]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (h.symm.trans ((DhcpEffect.Server.decline_effect inst s r iface _ _).mpr
              (.unnamed hn))))
    rw [hsid] at hsrv
    exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
      (Or.inl fun sid h => by simp [hsrv.2] at h))
  | Valid sid =>
    rw [hsid] at hsrv
    have hms : m.serverId = some (ip sid) := hsrv.2
    by_cases hself : selfOf config (ip sid)
    swap
    · have hd : decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid) = false :=
        decide_eq_false hself
      have hn : server.notice.Server.named inst s r = ok false := by
        simp only [named_spec inst hinv r, hsid, hd]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (h.symm.trans ((DhcpEffect.Server.decline_effect inst s r iface _ _).mpr
              (.unnamed hn))))
      exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
        (Or.inl fun sid' h => by rw [hms] at h; cases h; exact hself))
    have hd : decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid) = true :=
      decide_eq_true hself
    have hn : server.notice.Server.named inst s r = ok true := by
      simp only [named_spec inst hinv r, hsid, hd]
    cases hra : r.requested with
    | Absent =>
      have hv : server.request.Address.valid r.requested = ok none := by rw [valid_spec, hra]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (h.symm.trans ((DhcpEffect.Server.decline_effect inst s r iface _ _).mpr
              (.no_address hn hv))))
      rw [hra] at hreq
      exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
        (Or.inr fun ⟨a, ha, _⟩ => by simp [hreq.2] at ha))
    | Invalid =>
      have hv : server.request.Address.valid r.requested = ok none := by rw [valid_spec, hra]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (h.symm.trans ((DhcpEffect.Server.decline_effect inst s r iface _ _).mpr
              (.no_address hn hv))))
      rw [hra] at hreq
      exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
        (Or.inr fun ⟨a, ha, _⟩ => by simp [hreq.2] at ha))
    | Valid a =>
      rw [hra] at hreq
      have hmr : m.requestedIp = some (ip a) := hreq.2
      have hv : server.request.Address.valid r.requested = ok (some a) := by
        rw [valid_spec, hra]
      obtain ⟨ob, hob, hobs⟩ := DhcpServerOwns.owns_spec laws hinv req hkf iface a
      cases ob
      case false =>
        -- the address is not the client's: silent
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (h.symm.trans
          ((DhcpEffect.Server.decline_effect inst s r iface _ _).mpr
              (.not_owned hn hv hob))))
        exact answers_same hinv (fun h => by cases h) (by simp [replyOf])
          (decline_step_same _ _ _ _ _ m hop ht (Or.inr fun ⟨a', ha, hh⟩ => by
            obtain rfl : a' = ip a := Option.some.inj (ha.symm.trans hmr)
            exact absurd (hobs.mpr hh) (by simp)))
      have hheld : ∃ a', m.requestedIp = some a' ∧
          (dbOf inst s).holds (nowOf s) ((specCfg config).key m (ip iface)) a' :=
        ⟨ip a, hmr, hobs.mp rfl⟩
      obtain ⟨sd, backd, hsdref, ⟨hsdmut, hviewd, hbackd⟩⟩ :=
        lawful_view laws.declined s.arenas.declined
      have hdlen : s.declined_len.val ≤ sd.val.length := by
        have := hinv.dlen; rwa [hviewd] at this
      have hdecl : declinedOf inst s = sd.val.take s.declined_len.val := by
        simp only [declinedOf, hviewd]
      obtain ⟨room, hroomr, hrfalse, hrtrue⟩ :=
        DhcpServerCount.room_to_decline_spec inst s sd hsdref hdlen a
      rw [hinv.cfg] at hrfalse hrtrue
      have harena : s.declined_outside_max.val + poolCount config.pools.val = sd.val.length := by
        have := hinv.outsideMax; rwa [hviewd] at this
      have hout : (sd.val.take s.declined_len.val).countP
          (fun d => outside config.pools.val (ip (num d.address))) ≤
            s.declined_outside_max.val := by
        have := hinv.outsideRows; rwa [hdecl] at this
      cases room
      case false =>
        -- no row for an unmarked address outside every pool: refused,
        -- nothing changes
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (h.symm.trans
          ((DhcpEffect.Server.decline_effect inst s r iface _ _).mpr
              (.no_room hn hv hob hroomr))))
        obtain ⟨hoa, hnone, hcnt⟩ := hrfalse rfl
        refine ⟨⟨hinv, rfl, fun _ => ⟨rfl, Or.inr ⟨hop, ht, ⟨ip sid, hms, hself⟩, ⟨ip a, hmr,
          hoa, ⟨?_, ?_⟩⟩⟩⟩, fun hn => absurd rfl hn⟩, DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
        · rw [dbOf_unavailable, hdecl]
          rintro ⟨d, hd, hda⟩
          exact hnone d hd (ip_inj.mp hda)
        · rw [hviewd]
          omega
      have hroom' := hrtrue rfl
      obtain ⟨row, hrow, hrs⟩ := client_row_spec laws hinv req hkf iface
      obtain ⟨ns, hns, hnsv⟩ := now_s_spec inst s
      obtain ⟨o1, s1, hmark, ⟨hs1len, hcase⟩⟩ := mark_declined_spec sd s.declined_len a ns hdlen
      cases o1 with
      | none =>
        -- the table always has a row for it
        exfalso
        obtain ⟨-, hfull, hnone⟩ := hcase
        have hl : (sd.val.take s.declined_len.val).length = sd.val.length := by
          simp; omega
        have hpair : (sd.val.take s.declined_len.val).Pairwise
            (fun a b => a.address ≠ b.address) := by
          have := hinv.declAddrs; rwa [hdecl] at this
        rcases hroom' with hin | ⟨d, hd, hda⟩ | hlt
        · have := DhcpServerCount.room_inside config.pools.val _ _ _ hpair harena hout a hin hnone
          omega
        · exact hnone d hd hda
        · have := DhcpServerCount.room_outside config.pools.val _ _ _ hpair harena hlt
          omega
      | some n =>
        obtain ⟨hnl, hm⟩ := hcase
        rw [← hdecl] at hm
        -- the declined arena after the mark, whatever happens to the bindings
        have hdw : ∀ (x : server.Server M B O D Pl J), x.arenas.declined = backd s1 →
            x.declined_len = n →
            declinedOf inst x = s1.val.take n.val ∧
            (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst x.arenas.declined).length =
              sd.val.length := by
          intro x hx hxn
          obtain ⟨h1, h2⟩ := declinedOf_write hbackd hs1len hx
          rw [hxn] at h1
          exact ⟨h1, h2⟩
        -- the unavailable addresses and decline times the step makes
        have hdb : ∀ (x : server.Server M B O D Pl J), declinedOf inst x = s1.val.take n.val →
            (∀ y, (dbOf inst x).unavailable y ↔
              ((dbOf inst s).unavailable y ∨ m.requestedIp = some y)) ∧
            (∀ y, (dbOf inst x).declinedAt y =
              if m.requestedIp = some y then some (nowOf s) else (dbOf inst s).declinedAt y) := by
          intro x hx
          rw [dbOf_unavailable, dbOf_unavailable, dbOf_declinedAt, dbOf_declinedAt, hx, hmr]
          refine ⟨fun y => ?_, fun y => ?_⟩
          · rw [marked_unavailable hm y]; simp
          · rw [marked_declinedAt hm y, ← hnsv]; simp
        let sDecl : server.Server M B O D Pl J :=
          { s with declined_len := n, arenas := { s.arenas with declined := backd s1 } }
        obtain ⟨p1, hmp, hpg1, hpc1⟩ := DhcpServerPlacesInv.mark_noncount_inv inst laws sDecl a
          .Declined (Or.inl rfl)
          ⟨hinv.placesGeom.sum, hinv.placesGeom.len, hinv.placesGeom.links⟩
          ⟨hinv.placesCounts.recorded, hinv.placesCounts.live⟩
        let st1 : server.Server M B O D Pl J :=
          { sDecl with arenas := { sDecl.arenas with places := p1 } }
        cases row with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (h.symm.trans
            ((DhcpEffect.Server.decline_effect inst s r iface _ _).mpr
              (.no_row hn hv hob hroomr hrow hns hsdmut hmark hmp))))
          obtain ⟨hd', hdl'⟩ := hdw st1 rfl rfl
          obtain ⟨hun, hat⟩ := hdb _ hd'
          refine ⟨⟨inv_update hinv rfl rfl (Or.inl rfl) hinv.blen rfl hinv.olen
              (Or.inr ⟨a, ns, by rw [hnsv], hd' ▸ hm⟩) (by rw [hdl']; exact hnl) rfl rfl rfl
                (by rw [hdl', hviewd])
                (by rw [hd']; exact marked_count _ _ hm (hdecl ▸ hout) (hdecl ▸ hroom'))
                hpg1 hpc1, rfl,
                (fun h => by cases h), fun _ => step_ok_of_step ?_⟩,
              DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
          unfold Dhcp.ServerStep
          rw [hop, ht, hms]
          dsimp only
          refine ⟨rfl, fun _ => ⟨fun _ => ⟨hun, hat, ?_, fun _ _ => rfl⟩, fun hn => absurd hheld hn⟩, fun hn => absurd hself hn⟩
          rw [hrs]
          exact hrs
        | some j =>
          obtain ⟨hj, hsc, hfirst, hdbj⟩ := hrs
          obtain ⟨bv⟩ := bindings_view laws hinv
          have hsb := bv.as_ref
          have hmut := bv.as_mut
          have hview := bv.view
          have hback := bv.back_view
          have hrows := bv.rows
          have hlen := bv.len_le
          set sb := bv.slice
          set back := bv.back
          have hjs : j.val < sb.val.length := by rw [hrows] at hj; simp at hj; omega
          have hget : (rowsOf inst s)[j.val] = sb.val[j.val] := by simp [hrows]
          have hread := row_eq (sb := sb) st1 hsb j hjs
          by_cases ha : num sb.val[j.val].address = a
          swap
          · -- the client's binding is of another address: it stays
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (h.symm.trans
              ((DhcpEffect.Server.decline_effect inst s r iface _ _).mpr
              (.other hn hv hob hroomr hrow hns hsdmut hmark hmp hread ha))))
            obtain ⟨hd', hdl'⟩ := hdw st1 rfl rfl
            obtain ⟨hun, hat⟩ := hdb _ hd'
            refine ⟨⟨inv_update hinv rfl rfl (Or.inl rfl) hinv.blen rfl hinv.olen
                (Or.inr ⟨a, ns, by rw [hnsv], hd' ▸ hm⟩) (by rw [hdl']; exact hnl) rfl rfl rfl
                (by rw [hdl', hviewd])
                (by rw [hd']; exact marked_count _ _ hm (hdecl ▸ hout) (hdecl ▸ hroom'))
                hpg1 hpc1, rfl,
                (fun h => by cases h), fun _ => step_ok_of_step ?_⟩,
              DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
            unfold Dhcp.ServerStep
            rw [hop, ht, hms]
            dsimp only
            refine ⟨rfl, fun _ => ⟨fun _ => ⟨hun, hat, ?_, fun _ _ => rfl⟩, fun hn => absurd hheld hn⟩, fun hn => absurd hself hn⟩
            rw [hdbj]
            dsimp only
            have hne : ¬ m.requestedIp = some (bindingOf (rowsOf inst s)[j.val]).addr := by
              rw [hmr, hget]
              simp only [bindingOf, Option.some.injEq, ip_inj]
              exact fun he => ha he.symm
            split
            · rename_i hc; exact absurd hc hne
            · exact hdbj
          -- the client's binding is of the declined address: it is released
          obtain ⟨sb0, back0, hsb0, hmut0, hback0⟩ := laws.bindings s.arenas.bindings
          rw [hsb] at hsb0; cases DhcpServerEffect.ok_inj hsb0
          rw [hmut] at hmut0
          obtain ⟨-, hbeq⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj hmut0)
          subst hbeq
          have hjb : j.val < s.bindings_len.val := by
            rw [hrows, List.length_take] at hj; omega
          obtain ⟨p2, hunm2, hpg2, hpc2⟩ := DhcpServerPlacesCommit.release_places_inv inst laws
            st1 j sb back hjb hlen hsb hback0 hpg1 hpc1
          obtain ⟨⟨d, ib⟩, hidx, hd, hib⟩ := ok_of_spec (Slice.index_mut_usize_spec sb j hjs)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj (h.symm.trans
            ((DhcpEffect.Server.decline_effect inst s r iface _ _).mpr
              (.released hn hv hob hroomr hrow hns hsdmut hmark hmp hread ha hunm2 hmut hidx))))
          subst hd; subst hib
          obtain ⟨hr, hvlen, hK, hother⟩ := release_row (s' := { st1 with
              arenas := { st1.arenas with
                bindings := back (sb.set j { sb.val[j.val] with state := .Released })
                places := p2 } })
            hinv hview hback hrows hj hsc hfirst rfl rfl rfl
          obtain ⟨hd', hdl'⟩ := hdw { st1 with
              arenas := { st1.arenas with
                bindings := back (sb.set j { sb.val[j.val] with state := .Released })
                places := p2 } } rfl rfl
          obtain ⟨hun, hat⟩ := hdb _ hd'
          refine ⟨⟨inv_update hinv rfl rfl (Or.inr ⟨j.val, hj, .Released, hr⟩)
              (by rw [hvlen]; exact hinv.blen) rfl hinv.olen (Or.inr ⟨a, ns, by rw [hnsv], hd' ▸ hm⟩)
              (by rw [hdl']; exact hnl) rfl rfl rfl (by rw [hdl', hviewd])
              (by rw [hd']; exact marked_count _ _ hm (hdecl ▸ hout) (hdecl ▸ hroom'))
              hpg2 hpc2, rfl,
              (fun h => by cases h),
            fun _ => step_ok_of_step ?_⟩,
              DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
          unfold Dhcp.ServerStep
          rw [hop, ht, hms]
          dsimp only
          refine ⟨rfl, fun _ => ⟨fun _ => ⟨hun, hat, ?_, hother⟩, fun hn => absurd hheld hn⟩, fun hn => absurd hself hn⟩
          rw [hdbj]
          dsimp only
          have hpos : m.requestedIp = some (bindingOf (rowsOf inst s)[j.val]).addr := by
            rw [hmr, hget]
            simp only [bindingOf, Option.some.injEq, ip_inj]
            exact ha.symm
          split
          · exact Or.inr hK
          · rename_i hc; exact absurd hpos hc

end DhcpServerNotice
