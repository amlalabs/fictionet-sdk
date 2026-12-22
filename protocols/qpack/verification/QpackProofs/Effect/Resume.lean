module

public import QpackProofs.Effect.Section
import all FictionetProtoQpack.Groups.decoder_Decoder_resume

@[expose] public section

set_option autoImplicit false

/-! # Resuming and abandoning held sections (RFC 9204 sections 2.2.1,
2.2.2.2, 4.4.2)

`resume_spec`: once a stream is unblocked, `resume` decodes its earliest
held section, from the octets the caller kept for it, as
`Qpack.resumeSection` does, and drops it when it decodes. `abandon_spec`:
`abandon` drops a stream's held sections as `DecoderState.onAbandon`
does. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]

theorem abandon_holds (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (stream : U64) :
    ∃ d', decoder.Decoder.abandon so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d stream = ok d' ∧ DecoderHolds d' (st.onAbandon stream.val) := by
  obtain ⟨ab⟩ := abandon_spec d hd.held stream
  let d' := ab.d'
  have ha := ab.eq
  have hok := ab.held
  have hrows := ab.rowsEq
  have hlen := ab.lenEq
  have hsame := ab.same
  refine ⟨d', ha, ?_⟩
  have h1 : d'.table = d.table := by rw [← hsame]
  have h2 : ss.view d'.scratch = ss.view d.scratch := by rw [← hsame]
  have h3 : d'.capacity = d.capacity := by rw [← hsame]
  have h4 : d'.max_capacity = d.max_capacity := by rw [← hsame]
  have h5 : d'.inserted = d.inserted := by rw [← hsame]
  have h6 : d'.blocked_streams = d.blocked_streams := by rw [← hsame]
  have h7 : d'.limits = d.limits := by rw [← hsame]
  exact {
    table := by rw [h1]; exact hd.table
    room := by rw [h1, h4]; exact hd.room
    scratch := by rw [h2, h4]; exact hd.scratch
    max := by rw [h4]; exact hd.max
    capacity := by rw [h3]; exact hd.capacity
    capacity_le := hd.capacity_le
    size_le := hd.size_le
    inserted := by rw [h5]; exact hd.inserted
    inserted_lt := hd.inserted_lt
    live := hd.live
    blocked := by rw [h6]; exact hd.blocked
    held := hok
    rows := by rw [hrows]; exact filter_stream_match hd.rows stream
    limits := by rw [h7]; exact hd.limits
    held_room := by rw [hlen]; exact hd.held_room
    held_bounds := by
      rw [hrows]; intro r hr; exact hd.held_bounds r (List.mem_of_mem_filter hr) }

theorem find_none {rs : List decoder.Held} {bs : List Qpack.BlockedSection} (h : HeldMatch rs bs)
    (stream : U64) (hge : rs.length ≤ rs.findIdx fun r => r.stream = stream) :
    bs.find? (·.streamId == stream.val) = none := by
  have heq := findIdx_eq h stream
  have hlen := h.length
  have : bs.findIdx (·.streamId == stream.val) = bs.length := by
    have := List.findIdx_le_length (p := (·.streamId == stream.val)) (xs := bs); omega
  rw [List.findIdx_eq_length] at this
  rw [List.find?_eq_none]
  intro x hx; simp [this x hx]

/-- What `resume` may give, against `Qpack.resumeSection`. -/
theorem resume_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (stream : U64) (body : Slice U8) (hb : 2 * body.val.length ≤ Usize.max)
    (out : decoder.Lines LO LL) (hs : Storage out)
    (kept : ∀ b, st.blocked.find? (·.streamId == stream.val) = some b → octs body.val = b.rest) :
    ∃ r d' out', decoder.Decoder.resume so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d stream body out = ok (r, d', out') ∧
      out'.budget = out.budget ∧ ∃ ls, LinesHolds out' ls ∧
      match r with
      | none => Qpack.resumeSection (limsOf d) (policyOf d.excess) st stream.val = none ∧ d' = d
      | some o => ∃ b, st.streamUnblocked stream.val = true ∧
          st.blocked.find? (·.streamId == stream.val) = some b ∧
          Qpack.resumeSection (limsOf d) (policyOf d.excess) st stream.val =
            some (Qpack.decodeBody (limsOf d) (policyOf d.excess) st.table b.ric b.base b.rest
              (Qpack.isRequestStream stream.val)) ∧
          BodyOutcome (limsOf d) (policyOf d.excess) st.table b.ric b.base
            (Qpack.isRequestStream stream.val) b.rest out.budget.val ls o ∧
          (match o with
           | .Decoded ric => DecoderHolds d' (st.afterSection stream.val (.decoded ric.val ls))
           | _ => d' = d) := by
  unfold decoder.Decoder.resume
  obtain ⟨cl⟩ := clear_spec out hs
  let o1 := cl.out
  have hc := cl.eq
  have ho1 := cl.holds
  have hb1 := cl.budget
  have hs1 : Storage o1 := ho1.storage
  simp only [hc, bind_ok, blocks_spec d hd.held]
  have hun := unblocked_iff hd.rows stream st.table.insertCount
  rw [← hd.inserted] at hun
  by_cases hbl : ((rows d).any fun r => r.stream = stream &&
      decide (r.required.val > d.inserted.val)) = true
  · simp only [hbl, ↓reduceIte]
    exists none, d, o1
    refine ⟨rfl, hb1, ?_⟩
    exists []
    refine ⟨ho1, ?_, rfl⟩
    have : st.streamUnblocked stream.val = false := by
      simp only [Qpack.DecoderState.streamUnblocked]
      rw [← hd.inserted]
      cases h : (st.blocked.all fun b => b.streamId != stream.val || decide (b.ric ≤ d.inserted.val))
      · rfl
      · have := hun.mp h; rw [hbl] at this; cases this
    simp [Qpack.resumeSection, this]
  · simp only [Bool.not_eq_true] at hbl
    simp only [hbl, Bool.false_eq_true, ↓reduceIte]
    have hunb : st.streamUnblocked stream.val = true := by
      simp only [Qpack.DecoderState.streamUnblocked]
      rw [← hd.inserted]; exact hun.mpr hbl
    obtain ⟨i, hi, hiv⟩ := earliest_spec d hd.held stream
    simp only [hi, bind_ok]
    have hcount : (rows d).length = d.held_count.val := by simp [rows]; exact hd.held
    by_cases hge : i >= d.held_count
    · simp only [hge, ↓reduceIte]
      exists none, d, o1
      refine ⟨rfl, hb1, ?_⟩
      exists []
      refine ⟨ho1, ?_, rfl⟩
      have := (UScalar.le_equiv _ _).mp hge
      have hn := find_none hd.rows stream (by rw [← hiv, hcount]; exact this)
      simp [Qpack.resumeSection, hunb, hn]
    · simp only [hge, ↓reduceIte]
      have hlt : i.val < d.held_count.val := by
        have : ¬ d.held_count.val ≤ i.val := fun x => hge ((UScalar.le_equiv _ _).mpr x)
        omega
      obtain ⟨fo⟩ := find_eq hd.rows stream i.val hiv (by rw [hcount]; exact hlt)
      let r := fo.row
      let b := fo.blocked
      have hr := fo.rowEq
      have hfind := fo.findEq
      have hview := fo.viewEq
      have hheld := hd.held
      have hlt2 : i.val < (sh.view d.held).length := by simp only [HeldOk] at hheld; omega
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec (sh.view d.held) i hlt2)
      simp only [sh.as_ref, hx, bind_ok]
      have hxr : x = r := by
        have : (rows d)[i.val]? = some x := by
          simp only [rows, List.getElem?_take, hlt, ↓reduceIte]
          rw [hxv]; simp
        rw [hr] at this; cases this; rfl
      subst hxr
      obtain ⟨c, hcar, hcarv⟩ := carrier_of_spec stream
      simp only [hcar, bind_ok]
      have hmem : r ∈ rows d := List.mem_of_getElem? hr
      have hp := hd.held_bounds r hmem
      obtain ⟨db⟩ := decode_body_spec d st hd body hb
        (decoder.Prefix.mk r.required r.base) hp c o1 hs1
      have hdb_eq := db.eq
      simp only [o1] at hdb_eq
      simp only [hdb_eq, bind_ok, uncurry_apply_pair]
      simp only [heldView, blockedView, Prod.mk.injEq] at hview
      obtain ⟨_, hric, hbase⟩ := hview
      have hbo := db.outcome
      rw [kept b hfind, hcarv] at hbo
      simp only at hbo
      rw [hric, hbase, hb1] at hbo
      have hres : Qpack.resumeSection (limsOf d) (policyOf d.excess) st stream.val =
          some (Qpack.decodeBody (limsOf d) (policyOf d.excess) st.table b.ric b.base b.rest
            (Qpack.isRequestStream stream.val)) := by
        simp [Qpack.resumeSection, hunb, hfind, b]
      cases ho_eq : db.o with
      | Decoded ric =>
        rw [ho_eq] at hbo
        simp only [bind_ok, ↓reduceIte]
        obtain ⟨dr⟩ := drop_held_spec d hd.held i hlt
        let d' := dr.d'
        have hdrop := dr.eq
        have hok := dr.held
        have hrows := dr.rowsEq
        have hlen := dr.lenEq
        have hsame := dr.same
        simp only [hdrop, bind_ok]
        exists some (.Decoded ric), d', db.out'
        refine ⟨rfl, by rw [db.budget, hb1], ?_⟩
        exists db.ls
        refine ⟨db.holds, ?_⟩
        exists b
        refine ⟨hunb, hfind, hres, ?_⟩
        refine ⟨hbo, ?_⟩
        have h1 : d'.table = d.table := by rw [← hsame]
        have h2 : ss.view d'.scratch = ss.view d.scratch := by rw [← hsame]
        have h3 : d'.capacity = d.capacity := by rw [← hsame]
        have h4 : d'.max_capacity = d.max_capacity := by rw [← hsame]
        have h5 : d'.inserted = d.inserted := by rw [← hsame]
        have h6 : d'.blocked_streams = d.blocked_streams := by rw [← hsame]
        have h7 : d'.limits = d.limits := by rw [← hsame]
        have hm : HeldMatch (rows d') (st.blocked.eraseP (·.streamId == stream.val)) := by
          rw [hrows, hiv]
          exact eraseIdx_match hd.rows stream (by rw [← hiv, hcount]; exact hlt)
        have hbnd : ∀ r ∈ rows d', PrefixOk (decoder.Prefix.mk r.required r.base) := by
          rw [hrows]; intro r hr
          exact hd.held_bounds r ((List.eraseIdx_sublist _ _).subset hr)
        have hold : DecoderHolds d' { st with blocked := st.blocked.eraseP (·.streamId == stream.val) } := {
          table := by rw [h1]; exact hd.table
          room := by rw [h1, h4]; exact hd.room
          scratch := by rw [h2, h4]; exact hd.scratch
          max := by rw [h4]; exact hd.max
          capacity := by rw [h3]; exact hd.capacity
          capacity_le := hd.capacity_le
          size_le := hd.size_le
          inserted := by rw [h5]; exact hd.inserted
          inserted_lt := hd.inserted_lt
          live := hd.live
          blocked := by rw [h6]; exact hd.blocked
          held := hok
          rows := hm
          limits := by rw [h7]; exact hd.limits
          held_room := by rw [hlen]; exact hd.held_room
          held_bounds := hbnd }
        simp only [Qpack.DecoderState.afterSection]
        split
        · exact hold
        · exact { hold with }
      | Failed sc =>
        rw [ho_eq] at hbo
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        exists some (.Failed sc), d, db.out'
        refine ⟨rfl, by rw [db.budget, hb1], ?_⟩
        exists db.ls
        refine ⟨db.holds, ?_⟩
        refine ⟨b, hunb, hfind, ?_⟩
        exact ⟨hres, hbo, rfl⟩
      | TooLarge =>
        rw [ho_eq] at hbo
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        exists some .TooLarge, d, db.out'
        refine ⟨rfl, by rw [db.budget, hb1], ?_⟩
        exists db.ls
        refine ⟨db.holds, ?_⟩
        refine ⟨b, hunb, hfind, ?_⟩
        exact ⟨hres, hbo, rfl⟩
      | Blocked a b2 c2 => rw [ho_eq] at hbo; exact absurd hbo id
      | Full => rw [ho_eq] at hbo; exact absurd hbo id

end QpackRefines
