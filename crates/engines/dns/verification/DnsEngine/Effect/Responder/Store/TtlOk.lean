import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::ttl_ok`, the one place proofs read it

`ttl_ok` reads the TYPE the new record covers (`covered`, of its RDATA
`data`) and walks the record rows in order: it refuses with `Ttl` at the
first row of CLASS `class` and TYPE `kind` with another TTL, owned by
`owner`, that covers the same TYPE (RFC 2181 5.2); `Ok` past the last row.
`ttl_ok_effect` states the walk as a `Scan` whose index steps are
`TtlOk.Hit` and `TtlOk.Pass`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `i` is of the RRSet the new record joins and has another TTL. -/
inductive TtlOk.Hit (s : responder.Server M Z R B O S X) («class» : U16) (owner : Slice U8)
    (kind : U16) (ttl : U32) (cover : U16) (i : Usize) : Prop
  | mk {row : responder.RecordRow} {o : Slice U8} {b : Bool} {c : U16}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : (((row.class = «class») && (row.kind = kind)) && (row.ttl != ttl)) = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (owned : responder.store.Server.owned_by MI s i owner 0#usize = ok b)
      (covers : responder.store.covered row.kind o row.data = ok c)
      (same : (b && (c = cover)) = true)

/-- Row `i` is of another CLASS or TYPE, has the TTL, or is of another RRSet. -/
inductive TtlOk.Pass (s : responder.Server M Z R B O S X) («class» : U16) (owner : Slice U8)
    (kind : U16) (ttl : U32) (cover : U16) (i : Usize) : Prop
  | other {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cond : (((row.class = «class») && (row.kind = kind)) && (row.ttl != ttl)) ≠ true)
  | miss {row : responder.RecordRow} {o : Slice U8} {b : Bool} {c : U16}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : (((row.class = «class») && (row.kind = kind)) && (row.ttl != ttl)) = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (owned : responder.store.Server.owned_by MI s i owner 0#usize = ok b)
      (covers : responder.store.covered row.kind o row.data = ok c)
      (other : (b && (c = cover)) ≠ true)

/-- The walk of `ttl_ok`'s loop from row `i`, for the TYPE `cover` the new record covers. -/
def TtlOk (s : responder.Server M Z R B O S X) («class» : U16) (owner : Slice U8) (kind : U16)
    (ttl : U32) (cover : U16) : Usize → core.result.Result Unit responder.Refusal → Prop :=
  Scan s.records_len.val (TtlOk.Pass MI s «class» owner kind ttl cover)
    (fun i v => v = core.result.Result.Err responder.Refusal.Ttl ∧
      TtlOk.Hit MI s «class» owner kind ttl cover i)
    (core.result.Result.Ok ())

private theorem ttl_ok_step (s : responder.Server M Z R B O S X) («class» : U16) (owner : Slice U8)
    (kind : U16) (ttl : U32) (cover : U16) (i : Usize) (v : core.result.Result Unit responder.Refusal)
    (hi : i.val < s.records_len.val) :
    responder.store.Server.ttl_ok_loop MI s «class» owner kind ttl cover i = ok v ↔
      (v = core.result.Result.Err responder.Refusal.Ttl ∧
          TtlOk.Hit MI s «class» owner kind ttl cover i) ∨
        (∃ i1 : Usize, ScanPast (TtlOk.Pass MI s «class» owner kind ttl cover) i i1 (
          responder.store.Server.ttl_ok_loop MI s «class» owner kind ttl cover i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.ttl_ok_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    by_cases hc : (((row.class = «class») && (row.kind = kind)) && (row.ttl != ttl)) = true
    · rw [ite_yes hc] at h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      obtain ⟨c, hcv, h⟩ := bind_ok_iff.mp h
      by_cases hm : (b && (c = cover)) = true
      · rw [ite_yes hm] at h
        exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, TtlOk.Hit.mk hrow hc ho hb hcv hm⟩
      · rw [ite_no hm] at h
        obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
        rw [hi1] at hj
        have hj' := DnsEffect.Lib.ok_inj hj
        subst hj'
        exact Or.inr ⟨i1, { pass := TtlOk.Pass.miss hrow hc ho hb hcv hm, succ := hi1v, rest := h }⟩
    · rw [ite_no hc] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := TtlOk.Pass.other hrow hc, succ := hi1v, rest := h }⟩
  · rintro (⟨rfl, hit⟩ | ⟨j, hpast⟩)
    · cases hit with
      | mk hrow hc ho hb hcv hm =>
        simp only [hrow, bind_ok, ite_yes hc, ho, hb, hcv, ite_yes hm]
    · have pass := hpast.pass; have hj := hpast.succ; have hf := hpast.rest
      have he : j = i1 := usize_eq (hj.trans hi1v.symm)
      subst he
      cases pass with
      | other hrow hc =>
        simp only [hrow, bind_ok, ite_no hc, hi1, hf]
      | miss hrow hc ho hb hcv hm =>
        simp only [hrow, bind_ok, ite_yes hc, ho, hb, hcv, ite_no hm, hi1, hf]

private theorem ttl_ok_stop (s : responder.Server M Z R B O S X) («class» : U16) (owner : Slice U8)
    (kind : U16) (ttl : U32) (cover : U16) (i : Usize) (hi : s.records_len.val ≤ i.val) :
    responder.store.Server.ttl_ok_loop MI s «class» owner kind ttl cover i =
      ok (core.result.Result.Ok ()) := by
  rw [responder.store.Server.ttl_ok_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The walk of `ttl_ok`'s loop from row 0. -/
theorem ttl_ok_loop_effect (s : responder.Server M Z R B O S X) («class» : U16) (owner : Slice U8)
    (kind : U16) (ttl : U32) (cover : U16) (v : core.result.Result Unit responder.Refusal) :
    responder.store.Server.ttl_ok_loop MI s «class» owner kind ttl cover 0#usize = ok v ↔
      TtlOk MI s «class» owner kind ttl cover 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.store.Server.ttl_ok_loop MI s «class» owner kind ttl cover i)
    (fun i v hi => ttl_ok_step MI s «class» owner kind ttl cover i v hi)
    (fun i hi => ttl_ok_stop MI s «class» owner kind ttl cover i hi) 0#usize v

/-- The effect of `Server::ttl_ok`: the TYPE the record covers, then the walk. -/
theorem ttl_ok_effect (s : responder.Server M Z R B O S X) («class» : U16) (owner : Slice U8)
    (kind : U16) (ttl : U32) (data : Slice U8) (v : core.result.Result Unit responder.Refusal) :
    responder.store.Server.ttl_ok MI s «class» owner kind ttl data = ok v ↔
      ∃ cover, responder.store.covered kind data 0#usize = ok cover ∧
        TtlOk MI s «class» owner kind ttl cover 0#usize v := by
  unfold responder.store.Server.ttl_ok
  constructor
  · intro h
    obtain ⟨cover, hc, h⟩ := bind_ok_iff.mp h
    exact ⟨cover, hc, (ttl_ok_loop_effect MI s «class» owner kind ttl cover v).mp h⟩
  · rintro ⟨cover, hc, h⟩
    rw [hc, bind_ok]
    exact (ttl_ok_loop_effect MI s «class» owner kind ttl cover v).mpr h

end DnsEffect.Responder.Store
