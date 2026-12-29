import Http1Engine.Effect.Http1.RetryOfferDone

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok ok_eq_ok)
open Http1Bridge http1.lines

set_option autoImplicit false

namespace Http1EnginePorts.Offer

open Http1EngineRuns http1.decoder

variable {H L : Usize} {d next : Decoder H L} {st : Step}

theorem Ready.away (held : Ready d) (info : DecoderMeta d next) (ne : next.state ≠ .Head) :
    Ready next := by
  intro server
  refine ⟨?_, fun h => absurd h ne⟩
  rw [info.head_bounds]
  exact (held (info.server.symm.trans server)).1

private theorem head {seg} (held : Ready d) (state : d.state = .Head)
    (run : d.step seg = ok (st, next)) : Ready next ∧ Report next st.event := by
  have info := decoder_step_meta d seg run
  by_cases server : d.server = true
  · obtain ⟨lim, scan⟩ := held server
    have read := Http1Rfc.step_in_head d seg state run
    unfold Decoder.head at read
    iterate 2 obtain ⟨_, _, read⟩ := bind_eq_ok.mp read
    split at read
    · cases ok_eq_ok.mp read
      exact ⟨held, by simp [Report]⟩
    refine (bind_eq_ok.mp read).elim fun result pair => ?_
    obtain ⟨⟨f, n⟩, first⟩ := result
    obtain ⟨scanned, read⟩ := pair
    have m := scan_meta d _ _ scanned
    have rows := decodeScan lim (scan state) scanned
    simp only [uncurry_apply_pair, lift, bind_ok] at read
    obtain ⟨mid, origin, read⟩ := bind_eq_ok.mp read
    have props : mid.server = true ∧ Limits H mid.head_bounds ∧
        After H mid.head_bounds f mid.scanner mid.rows := by
      rw [← m.head_bounds] at lim rows
      split at origin <;> cases ok_eq_ok.mp origin <;> exact ⟨m.server.trans server, lim, rows⟩
    obtain ⟨more, test, read⟩ := bind_eq_ok.mp read
    split at read
    · have isMore : f = .More := by cases f <;> simp_all only [ok.injEq, Bool.false_eq_true]
      cases ok_eq_ok.mp read
      exact ⟨fun _ => ⟨props.2.1, fun _ => props.2.2.2 isMore⟩, by simp [Report]⟩
    rw [ite_eq_left props.1] at read
    obtain ⟨p, finished, read⟩ := bind_eq_ok.mp read
    have post := done (next := p.1) (st := p.2) props.2.1 props.2.2.1 finished
    cases ok_eq_ok.mp read
    exact ⟨held.away info post.1, fun _ => post.2⟩
  refine ⟨fun h => absurd (info.server.symm.trans h) server, ?_⟩
  have ev := (decoder_step_head_enter d seg state run).client_event (by simpa using server)
  cases ev <;> simp_all [Report]

theorem Ready.step {seg} (held : Ready d) (run : d.step seg = ok (st, next)) :
    Ready next ∧ Report next st.event := by
  by_cases state : d.state = .Head
  · exact head held state run
  by_cases live : ∀ a, d.state ≠ .Stopped a
  · have post := decoder_step_body d seg state live run
    refine ⟨held.away (decoder_step_meta d seg run) post.not_head, ?_⟩
    have ev := post.out.body_event
    unfold Http1DecoderBody.BodyEvent at ev
    unfold Report
    grind
  obtain ⟨a, stopped⟩ := Classical.not_forall.mp live
  simp only [ne_eq, not_not] at stopped
  rw [Decoder.step, Decoder.step_loop.eq_1] at run
  simp only [Decoder.advance, stopped, uncurry_apply_pair, bind_ok, ↓reduceIte] at run
  rw [Decoder.step_loop.eq_1] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  cases ok_eq_ok.mp run
  exact ⟨held, by simp [Report]⟩


theorem Ready.eof (held : Ready d) (run : d.end = ok (st, next)) :
    Ready next ∧ Report next st.event := by
  have info := (decoder_end_meta d run).dmeta
  simp only [Decoder.end, lift, bind_ok] at run
  refine (bind_eq_ok.mp run).elim fun result pair => ?_
  obtain ⟨mid, out⟩ := result
  obtain ⟨read, run⟩ := pair
  have post : mid.state ≠ .Head ∧ Report mid out.event ∨ mid = d ∧ out.event = none := by
    split at read
    · rename_i state
      split at read
      · rename_i buffered
        have server : d.server = true := by simp at buffered; tauto
        obtain ⟨lim, scan⟩ := held server
        have result := done lim ((scan state).after (f := .More)).1 read
        exact Or.inl ⟨result.1, fun _ => result.2⟩
      · cases ok_eq_ok.mp read; exact Or.inr ⟨rfl, rfl⟩
    all_goals first
      | (cases ok_eq_ok.mp read; exact Or.inr ⟨rfl, rfl⟩)
      | (unfold Decoder.finish Decoder.stop at read; cases ok_eq_ok.mp read
         exact Or.inl ⟨by simp, by simp [Report]⟩)
  simp only [uncurry_apply_pair] at run
  split at run <;> cases ok_eq_ok.mp run
  · refine ⟨held.away info (by simp), ?_⟩
    rcases post with p | p
    · exact p.2
    · simp [Report, p.2]
  rcases post with p | p
  · exact ⟨held.away info p.1, p.2⟩
  exact ⟨p.1.symm ▸ held, by simp [Report, p.2]⟩

end Http1EnginePorts.Offer
