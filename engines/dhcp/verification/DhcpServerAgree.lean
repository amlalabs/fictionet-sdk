import DhcpServerNak
import DhcpServerSelect

/-! # An ACK keeps to the offer it accepts

RFC 2131 section 3.1: the configuration parameters of a DHCPACK should
not conflict with those of the DHCPOFFER the client accepts. The spec's
`LeaseReply` packs the selection less every parameter `offerAgrees`
rejects, so `leaseReply_consistent` gives `ConsistentOffer` for every
allowed ACK. For the translated `engines/dhcp/src`:

* `same_value_spec`: `same_value` is the equality of the spec values
  (with the generic `same` of `DhcpClientIdentified` on each list
  value, and the NetBIOS node type by the node it means);
* `conflict_spec`, `conflicts_spec`, `agreeing_with_spec`: one offer's
  parameters against the selection;
* `selects_spec` and `agreeing_spec`: `agreeing` is the selection
  filtered by `offerAgrees` over the held offers, for a request whose
  client key, server identifier and requested address the Rust ones
  stand for. No other premise. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)
open DhcpClient (w8 w16 w32 octs w32_eq_iff value parameter nodeType same_eq same_u8 same_u16
  same_u32 same_pair scan_spec)

namespace DhcpServer

/-! ## Values -/

theorem w16_eq_iff (x y : U16) : w16 x = w16 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg UInt16.toNat h
    simp only [w16, UInt16.toNat_ofNat'] at this
    rw [Nat.mod_eq_of_lt (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)] at this
    exact UScalar.eq_of_val_eq this
  · rintro rfl
    rfl

theorem map_eq_map_iff {α β : Type} {f : α → β} (hf : Function.Injective f) (a b : List α) :
    a.map f = b.map f ↔ a = b :=
  (List.map_injective_iff.mpr hf).eq_iff

theorem w8_injective : Function.Injective w8 := fun _ _ h => (w8_eq_iff _ _).mp h
theorem w16_injective : Function.Injective w16 := fun _ _ h => (w16_eq_iff _ _).mp h
theorem w32_injective : Function.Injective w32 := fun _ _ h => (w32_eq_iff _ _).mp h

theorem pair_injective :
    Function.Injective (fun p : U32 × U32 => (w32 p.1, w32 p.2)) := by
  intro a b h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (w32_injective h.1) (w32_injective h.2)

/-- The node an octet means, by number: 2, 4 and 8 for P, M and H node,
1 for B node (`nodeType`). -/
def nodeNumber (x : U8) : Nat :=
  if x.val = 2 then 2 else if x.val = 4 then 4 else if x.val = 8 then 8 else 1

theorem nodeType_eq_iff (x y : U8) : nodeType x = nodeType y ↔ nodeNumber x = nodeNumber y := by
  unfold nodeType nodeNumber
  split_ifs <;> simp_all

theorem node_class_spec (x : U8) : ∃ c, node_class x = ok c ∧ c.val = nodeNumber x := by
  unfold node_class nodeNumber
  by_cases h2 : x.val = 2
  · have : x = 2#u8 := UScalar.eq_of_val_eq (by simp [h2])
    subst this
    exact ⟨_, rfl, rfl⟩
  by_cases h4 : x.val = 4
  · have : x = 4#u8 := UScalar.eq_of_val_eq (by simp [h4])
    subst this
    exact ⟨_, rfl, rfl⟩
  by_cases h8 : x.val = 8
  · have : x = 8#u8 := UScalar.eq_of_val_eq (by simp [h8])
    subst this
    exact ⟨_, rfl, rfl⟩
  have n2 : x ≠ 2#u8 := fun e => h2 (by simp [e])
  have n4 : x ≠ 4#u8 := fun e => h4 (by simp [e])
  have n8 : x ≠ 8#u8 := fun e => h8 (by simp [e])
  refine ⟨1#u8, ?_, ?_⟩
  · simp [n2, n4, n8]
  · simp [h2, h4, h8]

theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-- `same_value` is the equality of the spec values. -/
theorem same_value_spec (a b : Value) : same_value a b = ok (decide (value a = value b)) := by
  cases a <;> cases b <;> simp only [same_value, value, reduceCtorEq, decide_false]
  case Addr.Addr x y => simp [w32_eq_iff]
  case Addrs.Addrs x y =>
    rw [same_eq _ same_u32, vec_deref_val, vec_deref_val]
    simp [map_eq_map_iff w32_injective]
  case AddrPairs.AddrPairs x y =>
    rw [same_eq _ same_pair, vec_deref_val, vec_deref_val]
    simp only [DhcpEngineSpec.Value.addrPairs.injEq, map_eq_map_iff pair_injective]
  case I32.I32 x y => simp [IScalar.eq_equiv]
  case U32.U32 x y => simp [w32_eq_iff]
  case U16.U16 x y => simp [w16_eq_iff]
  case U8.U8 x y => simp [w8_eq_iff]
  case Flag.Flag x y => simp
  case Text.Text x y =>
    rw [same_eq _ same_u8, vec_deref_val, vec_deref_val]
    simp [octs, map_eq_map_iff w8_injective]
  case Opaque.Opaque x y =>
    rw [same_eq _ same_u8, vec_deref_val, vec_deref_val]
    simp [octs, map_eq_map_iff w8_injective]
  case U16s.U16s x y =>
    rw [same_eq _ same_u16, vec_deref_val, vec_deref_val]
    simp [map_eq_map_iff w16_injective]
  case NodeType.NodeType x y =>
    obtain ⟨cx, hx, hxv⟩ := node_class_spec x
    obtain ⟨cy, hy, hyv⟩ := node_class_spec y
    simp only [hx, hy, bind_ok, DhcpEngineSpec.Value.nodeType.injEq, nodeType_eq_iff,
      ← hxv, ← hyv]
    simp [UScalar.eq_equiv]

/-! ## One offer -/

/-- An offered parameter `q` has `p`'s code and another value. -/
def conflictB (q p : Parameter) : Bool :=
  decide (q.code = p.code) && !decide (value q.value = value p.value)

theorem conflict_spec (q p : Parameter) : server.reply.conflict q p = ok (conflictB q p) := by
  unfold server.reply.conflict conflictB
  by_cases h : q.code = p.code
  · simp [h, same_value_spec]
  · simp [h]

theorem conflicts_spec (prior : Slice Parameter) (p : Parameter) :
    server.reply.conflicts prior p = ok (prior.val.any (conflictB · p)) := by
  unfold server.reply.conflicts
  rw [scan_spec prior (fun y => server.reply.conflict y p) _ (conflict_spec · p)
    (server.reply.conflicts_loop prior p)
    (fun i => by rw [server.reply.conflicts_loop]) 0#usize (by simp)]
  simp

/-- The loop of `agreeing_with` keeps, after `kept`, the parameters no
offered parameter conflicts with. -/
theorem agreeing_with_loop_spec (prior : Slice Parameter) :
    ∀ (l : List Parameter) (iter : alloc.vec.into_iter.IntoIter Parameter)
      (kept : alloc.vec.Vec Parameter), iter.val = l →
      kept.val.length + l.length ≤ Usize.max →
      ∃ v, server.reply.agreeing_with_loop iter prior kept = ok v ∧
        v.val = kept.val ++ l.filter (fun p => !prior.val.any (conflictB · p)) := by
  intro l
  induction l with
  | nil =>
    intro iter kept hl _
    have hnext : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none, iter) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · rename_i hd tl heq
        rw [hl] at heq
        cases heq
    refine ⟨kept, ?_, by simp⟩
    rw [server.reply.agreeing_with_loop, hnext, bind_ok]
    rfl
  | cons p rest ih =>
    intro iter kept hl hlen
    obtain ⟨it', hnext, hit⟩ : ∃ it' : alloc.vec.into_iter.IntoIter Parameter,
        alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some p, it') ∧ it'.val = rest := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rename_i heq
        rw [hl] at heq
        cases heq
      · rename_i hd tl heq
        rw [hl] at heq
        cases heq
        exact ⟨_, rfl, alloc.vec.Vec.from_val _ _⟩
    cases hc : prior.val.any (conflictB · p)
    · obtain ⟨kept1, hpush, hpv⟩ := ok_of_spec
        (alloc.vec.Vec.push_spec kept p (by simp at hlen; omega))
      obtain ⟨v, hv, hvv⟩ := ih it' kept1 hit
        (by simp only [hpv, List.length_append, List.length_singleton]; simp at hlen; omega)
      refine ⟨v, ?_, ?_⟩
      · rw [server.reply.agreeing_with_loop, hnext, bind_ok]
        change (do
          let b ← server.reply.conflicts prior p
          if b then server.reply.agreeing_with_loop it' prior kept
          else do
            let kept1 ← alloc.vec.Vec.push kept p
            server.reply.agreeing_with_loop it' prior kept1) = ok v
        simp only [conflicts_spec, hc, bind_ok, Bool.false_eq_true, ↓reduceIte, hpush, hv]
      · rw [hvv, hpv]
        simp [hc]
    · obtain ⟨v, hv, hvv⟩ := ih it' kept hit (by simp at hlen; omega)
      refine ⟨v, ?_, ?_⟩
      · rw [server.reply.agreeing_with_loop, hnext, bind_ok]
        change (do
          let b ← server.reply.conflicts prior p
          if b then server.reply.agreeing_with_loop it' prior kept
          else do
            let kept1 ← alloc.vec.Vec.push kept p
            server.reply.agreeing_with_loop it' prior kept1) = ok v
        simp only [conflicts_spec, hc, bind_ok, ↓reduceIte, hv]
      · rw [hvv]
        simp [hc]

theorem agreeing_with_spec (prior : Slice Parameter) (sel : alloc.vec.Vec Parameter) :
    ∃ v, server.reply.agreeing_with prior sel = ok v ∧
      v.val = sel.val.filter (fun p => !prior.val.any (conflictB · p)) := by
  obtain ⟨v, hv, hvv⟩ := agreeing_with_loop_spec prior sel.val sel (alloc.vec.Vec.new _) rfl
    (by simp [sel.property])
  refine ⟨v, ?_, by simpa using hvv⟩
  unfold server.reply.agreeing_with
  exact (bind_tc_ok (α := alloc.vec.into_iter.IntoIter Parameter) sel _).trans hv

/-- The Rust test of one offered parameter list is the spec's. -/
theorem agrees_view (prior : List Parameter) (p : Parameter) :
    (!prior.any (conflictB · p)) =
      (prior.map parameter).all (fun q => q.code != (parameter p).code ||
        q.value == (parameter p).value) := by
  induction prior with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.any_cons, Bool.not_or, List.map_cons, List.all_cons, ih]
    congr 1
    unfold conflictB parameter
    by_cases h : q.code = p.code <;> by_cases hv : value q.value = value p.value <;>
      simp [h, hv, w8_eq_iff]

/-! ## The held offers -/

/-- The request `m` selects the offer `o`: the test `offerAgrees` makes
before it compares values. -/
def chosen (m : DhcpEngineSpec.Message) (o : DhcpEngineSpec.Offer) : Bool :=
  m.serverId == o.message.serverId && m.requestedIp == some o.address &&
    o.key == DhcpEngineSpec.clientKey m

theorem offerAgrees_cons (o : DhcpEngineSpec.Offer) (os : List DhcpEngineSpec.Offer)
    (m : DhcpEngineSpec.Message) (p : DhcpEngineSpec.Parameter) :
    DhcpEngineSpec.offerAgrees (o :: os) m p =
      ((!chosen m o || o.message.parameters.all
          (fun prior => prior.code != p.code || prior.value == p.value)) &&
        DhcpEngineSpec.offerAgrees os m p) := by
  simp [DhcpEngineSpec.offerAgrees, chosen]

theorem selects_spec (o : server.HeldOffer) (k : server.ClientKey) (sid req : Option U32)
    (m : DhcpEngineSpec.Message) (hk : key k = DhcpEngineSpec.clientKey m)
    (hs : sid.map w32 = m.serverId) (hr : req.map w32 = m.requestedIp) :
    server.reply.selects o k sid req = ok (chosen m (offer o)) := by
  have w32_beq (a b : U32) : (w32 a == w32 b) = decide (a = b) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact w32_eq_iff a b
  unfold server.reply.selects chosen
  rw [← hs, ← hr, ← hk]
  cases sid <;> cases req <;>
    simp [offer, reply, same_key_spec, w32_beq, key_beq_comm (key o.key)]
  split <;> simp_all

/-- One selected offer filters the viewed selection by the spec's test. -/
theorem agreeing_with_view (prior : Slice Parameter) (sel : List Parameter) :
    (sel.filter (fun p => !prior.val.any (conflictB · p))).map parameter =
      (sel.map parameter).filter (fun p => (prior.val.map parameter).all
        (fun q => q.code != p.code || q.value == p.value)) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  exact agrees_view prior.val p

/-- The loop of `agreeing` from offer `i`. -/
theorem agreeing_loop_spec (offers : Slice server.HeldOffer) (k : server.ClientKey)
    (sid req : Option U32) (m : DhcpEngineSpec.Message)
    (hk : key k = DhcpEngineSpec.clientKey m) (hs : sid.map w32 = m.serverId)
    (hr : req.map w32 = m.requestedIp) :
    ∀ (n : Nat) (kept : alloc.vec.Vec Parameter) (i : Usize),
      offers.val.length - i.val ≤ n → i.val ≤ offers.val.length →
      ∃ v, server.reply.agreeing_loop offers k sid req kept i = ok v ∧
        v.val.map parameter = (kept.val.map parameter).filter
          (DhcpEngineSpec.offerAgrees ((offers.val.drop i.val).map offer) m) := by
  have hlen : (Slice.len offers).val = offers.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro kept i hk0 hle
    have hge : ¬ i < Slice.len offers := by rw [UScalar.lt_equiv, hlen]; omega
    refine ⟨kept, ?_, ?_⟩
    · rw [server.reply.agreeing_loop]; simp only [hge, ↓reduceIte]
    · have : offers.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [this, List.map_nil]
      change _ = List.filter (fun _ => true) _
      simp
  | succ n ih =>
    intro kept i hk0 hle
    by_cases hi : i.val < offers.val.length
    · have hlt : i < Slice.len offers := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec offers i hi)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hdrop : offers.val.drop i.val = o :: offers.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hov]
      cases hc : chosen m (offer o)
      · obtain ⟨v, hv, hvv⟩ := ih kept i2 (by omega) (by omega)
        refine ⟨v, ?_, ?_⟩
        · rw [server.reply.agreeing_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, selects_spec o k sid req m hk hs hr, hc,
            Bool.false_eq_true, hi2, hv]
        · rw [hvv, hi2', hdrop, List.map_cons]
          apply List.filter_congr
          intro p _
          rw [offerAgrees_cons, hc]
          simp
      · obtain ⟨v1, hv1, hv1v⟩ := agreeing_with_spec
          (alloc.vec.Vec.deref o.message.parameters) kept
        obtain ⟨v, hv, hvv⟩ := ih v1 i2 (by omega) (by omega)
        refine ⟨v, ?_, ?_⟩
        · rw [server.reply.agreeing_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, selects_spec o k sid req m hk hs hr, hc,
            hv1, hi2, hv]
        · rw [hvv, hi2', hdrop, List.map_cons, hv1v, agreeing_with_view, List.filter_filter]
          apply List.filter_congr
          intro p _
          rw [offerAgrees_cons, hc]
          simp [offer, reply, vec_deref_val, Bool.and_comm]
    · have hge : ¬ i < Slice.len offers := by rw [UScalar.lt_equiv, hlen]; omega
      refine ⟨kept, ?_, ?_⟩
      · rw [server.reply.agreeing_loop]; simp only [hge, ↓reduceIte]
      · have : offers.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [this, List.map_nil]
        change _ = List.filter (fun _ => true) _
        simp

/-- `agreeing` is the selection filtered by `offerAgrees` over the held
offers (RFC 2131 section 3.1), for a request whose client key, server
identifier and requested address the Rust ones stand for. -/
theorem agreeing_spec (offers : Slice server.HeldOffer) (k : server.ClientKey)
    (sid req : Option U32) (sel : alloc.vec.Vec Parameter) (m : DhcpEngineSpec.Message)
    (hk : key k = DhcpEngineSpec.clientKey m) (hs : sid.map w32 = m.serverId)
    (hr : req.map w32 = m.requestedIp) :
    ∃ v, server.reply.agreeing offers k sid req sel = ok v ∧
      v.val.map parameter = (sel.val.map parameter).filter
        (DhcpEngineSpec.offerAgrees (offers.val.map offer) m) := by
  obtain ⟨v, hv, hvv⟩ := agreeing_loop_spec offers k sid req m hk hs hr _ sel 0#usize
    (Nat.le_refl _) (by simp)
  exact ⟨v, hv, by simpa using hvv⟩

#print axioms same_value_spec
#print axioms conflict_spec
#print axioms conflicts_spec
#print axioms agreeing_with_spec
#print axioms selects_spec
#print axioms agreeing_spec

end DhcpServer
