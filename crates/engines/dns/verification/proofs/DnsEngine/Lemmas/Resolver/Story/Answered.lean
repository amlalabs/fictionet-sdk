import DnsEngine.Lemmas.Resolver.Story.Faulted
import DnsEngine.Lemmas.Resolver.Story.Replied

/-! # The story of a lookup after a reply to its query -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {opened : Nat} {run : List Event} {h a : Nat} {request : Request}
  {path : Path} {x x' : Held} {ps : List Nat} {place : Usize} {p : Nat} {flight : lookup.Attempt}
  {s : Sent} {m : Dns.Message} {e : Event}

/-- With the reply that the last event is, the lookup is told. -/
theorem Heard.told (going : Going set opened run h a request path x ps)
    (heard : Heard run e h x ps place p flight s m) (whole : m.header.tc = false)
    {result : Dns.Resolver.Result} (well : ¬ Fault request.question s m)
    (last : ¬ ∃ t, LeadsTo request.question (path.name request.question run.length) m t)
    (right : Right { request.question with qname := path.name request.question run.length } m
      result) : Told (run ++ [e]) h a request path m result := by
  have here := heard.here going
  refine ⟨p, run.length, _, s, by rw [going.known.since]; exact here.1.trans here.2.2.1, by simp,
    heard.uses going whole, heard.first going, well, fun k _ _ after before => ?_, ?_⟩
  · simp at before; omega
  · unfold Means
    rw [going.known.name]
    exact ⟨last, right⟩

/-- What the program is given for a lookup, in the run. -/
def GivesData (set : Settings) (run : List Event) (h a : Nat) (request : Request)
    (m : Dns.Message) (new : names.Name) : Prop :=
  ∃ path owner, Kept set run h a request path ∧ Known run h a request path ∧
    DnsResponderRun.IsName new owner ∧
    ∀ rs, (∀ b, b ∈ rs ↔ b ∈ m.answer ∧ Dns.Name.Equiv b.name owner ∧
      Selected request.question b) → Told run h a request path m (.data rs)

/-- Whatever the reply means, the lookup keeps its story, or its data go to the program. -/
theorem Heard.replied (kept : Kept set run h a request path)
    (going : Going set opened run h a request path x ps)
    (heard : Heard run e h x ps place p flight s m)
    (count : x.row.attempts.val = x.attempts.length)
    (fresh : x.row.preferred ≠ none → x.attempts = []) {octets : Slice U8} {msg : message.Message}
    (read : ReadFrom octets msg m) {now : U64} {sends : U32} {taken : Taken}
    (did : x.Replied now sends flight place m msg taken x') :
    match taken with
    | .Answer handle new => handle = x.row.handle ∧ x' = x.become .Free ∧
        GivesData set (run ++ [e]) h a request m new
    | _ => Stands set opened (run ++ [e]) h a request x' := by
  have known := going.known
  have first := heard.first going
  have low : run.length < (run ++ [e]).length := by simp
  have quiet : NoQuery (run ++ [e]) h run.length (run ++ [e]).length := fun k _ _ _ before => by
    simp at before; omega
  -- The path stays when the reply does not lead on.
  have stays (last : Usable set (run ++ [e]) h a request p run.length m → ∀ t,
      LeadsTo request.question (path.name request.question run.length) m t →
        ¬ OneCanonical request.question (path.name request.question run.length) m) :
      Kept set (run ++ [e]) h a request path :=
    kept.stays known heard.other heard.inTime fun p' r t use => by
      obtain ⟨rfl, rfl⟩ := heard.used going use
      exact last use t
  have takes {row : lookup.LookupRow} (is_ : row = x.row)
      (well : ¬ (row.edns = true ∧ (m.rcode = Dns.Rcode.badVers ∨ m.opt? = none ∧
        (m.rcode = Dns.Rcode.formErr ∨ m.rcode = Dns.Rcode.notImp ∨ row.mode = .Required)))) :
      ¬ RefusesEdns s m := fun ⟨offers, _, refuses⟩ =>
    well (is_ ▸ ⟨(heard.offers going).1 offers, refuses.imp_right (.imp_right (.imp_right .inl))⟩)
  obtain ⟨n, valid, asks, same⟩ : ∃ n : Dns.Name, n.Valid ∧ s.qname = n.flat ∧
      Dns.Name.Equiv n (path.name request.question run.length) := by
    obtain ⟨_, cased, rfl⟩ := heard.by_
    exact cased_named going.asking.valid going.asking.named cased
  cases did with
  | overTcp host remote left preferred cut route less _ =>
    obtain ⟨kept, going⟩ := heard.overTcp going kept cut route less
    exact ⟨path, kept, .inl ⟨[], going⟩⟩
  | cut key cut route =>
    refine ⟨path, stays fun use => absurd (use.whole.symm.trans cut) nofun, .inr ⟨_,
      heard.ends going (.inl ⟨by simp [FromReply], .inr (.inl ⟨p, _, _, s, m, low, quiet, first,
        .inl ⟨cut, key.val, by rw [route]; rfl⟩⟩)⟩)⟩⟩
  | noEdns whole offers needs refuses =>
    refine ⟨path, stays fun use t leads => ?_, .inr ⟨_,
      heard.ends going (.inl ⟨by simp [FromReply], .inr (.inl ⟨p, _, _, s, m, low, quiet, first,
        .inr ⟨going.bounds.needs.2 needs, refuses.symm⟩⟩)⟩)⟩⟩
    rcases refuses with code | none_
    · exact absurd (code.symm.trans leads.2.2.1) (by decide)
    · exact absurd none_ (use.edns (going.bounds.needs.2 needs))
  | withoutEdns left servers whole offers needs refuses less same =>
    obtain ⟨kept, going⟩ := heard.withoutEdns going kept ⟨(heard.offers going).2 offers, whole,
      refuses⟩ needs less same
    exact ⟨path, kept, .inl ⟨[], going⟩⟩
  | fault _ after server whole well bad from_ servers goes =>
    have takes := takes rfl well
    obtain ⟨fault, odd⟩ : Fault request.question s m ∧ ∀ t,
        LeadsTo request.question (path.name request.question run.length) m t →
          ¬ OneCanonical request.question (path.name request.question run.length) m := by
      rcases bad with ⟨other, notNx⟩ | ⟨code, run⟩
      · exact ⟨⟨n, asks, whole, notNx, takes, .inl other⟩, fun t leads => absurd leads.2.2.1 other⟩
      · exact found_says read going.asking.valid going.asking.named going.asking.type
          going.asking.class valid asks same takes whole code run
    have kept := stays fun _ => odd
    rcases goes with ⟨all, rfl, row, attempts⟩ | ⟨-, rfl, left, count', less, row, attempts⟩
    · have serving := heard.removes going fault from_ servers
      have ends := heard.ends going (why := .NoServers) (.inl ⟨by simp [FromReply],
        .inr (.inr (.inl fun server mem => ?_))⟩)
      · exact ⟨path, kept, .inr ⟨_, by rw [row], ends.known, ends.last, ends.cause⟩⟩
      · obtain ⟨s₁, mem, -, failed⟩ := serving.servers server mem
        exact failed (all s₁ mem)
    · exact ⟨path, kept, .inl
        ⟨_, heard.remains going fault from_ servers count
          (by_contra fun some_ => by have := heard.asked; simp [fresh some_] at this) less row attempts⟩⟩
  | found _ _ found whole well fine tells goes =>
    have means := found_says read going.asking.valid going.asking.named going.asking.type
      going.asking.class valid asks same (takes rfl well) whole fine tells
    cases found with
    | Bizarre => exact goes.elim
    | LeadsTo new =>
      obtain ⟨rfl, rfl⟩ := goes
      obtain ⟨well, t, valid, named, leads⟩ := means
      obtain ⟨kept, going⟩ := heard.leadsTo going kept whole well valid named leads
      exact ⟨_, kept, .inl ⟨[], going⟩⟩
    | Data new =>
      obtain ⟨rfl, rfl⟩ := goes
      obtain ⟨owner, named, means⟩ := means
      classical
      have last := (means (m.answer.filter fun b => Dns.Name.Equiv b.name owner ∧
        Selected { request.question with qname := path.name request.question run.length } b)
        fun b => by rw [List.mem_filter, decide_eq_true_iff]).2.1
      exact ⟨rfl, rfl, path, owner, stays fun _ t leads => absurd ⟨t, leads⟩ last,
        known.snoc heard.other.frees, named, fun rs all =>
          have ⟨well, last, right⟩ := means rs all
          heard.told going whole well last right⟩
    | NameError | NoData | Loop =>
      obtain ⟨rfl, rfl⟩ := goes
      obtain ⟨well, last, right⟩ := means
      exact ⟨path, stays fun _ t leads => absurd ⟨t, leads⟩ last, .inr ⟨_, heard.ends going
        (.inr ⟨by simp [FromReply], m, heard.told going whole well last right⟩)⟩⟩

end DnsResolver
