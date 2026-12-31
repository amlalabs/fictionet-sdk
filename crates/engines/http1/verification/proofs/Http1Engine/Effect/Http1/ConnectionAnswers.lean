import Http1Engine.Effect.Core.Admissible
import Http1Engine.Effect.Http1.RetryConnectionOptions

/-! # A check that ended needed no answer the program did not give

Whatever the encoder read with the program's knowledge, it reads with the
same knowledge made total. So what is proved of total knowledge holds of
every check that ended. -/

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok)
open http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} (api : Knowledge K)

open Classical in
private noncomputable def settled (r : Result Bool) : Result Bool :=
  if ∃ b, r = ok b then r else ok false

/-- The program's knowledge, with no for an answer where it gives none. -/
noncomputable def total : Knowledge K :=
  { api with
    connection_specific := fun k nm => settled (api.connection_specific k nm)
    end_to_end := fun k nm => settled (api.end_to_end k nm) }

private theorem settled_returns (r : Result Bool) : ∃ b, settled r = ok b := by
  unfold settled; split
  · assumption
  · exact ⟨_, rfl⟩

theorem total_queries : ConnectionQueries (total api) :=
  ⟨fun _ _ => settled_returns _, fun _ _ => settled_returns _⟩

private def Keeps {A : Type} (x y : Result A) : Prop := Ok x fun r => y = ok r

private theorem Keeps.same {A : Type} (x : Result A) : Keeps x x := fun _ run => run

private theorem Keeps.bind {A C : Type} {x y : Result A} {f g : A → Result C} (first : Keeps x y)
    (rest : ∀ a, Keeps (f a) (g a)) : Keeps (x >>= f) (y >>= g) := fun r run => by
  obtain ⟨a, head, tail⟩ := bind_eq_ok.mp run
  exact bind_eq_ok.mpr ⟨a, first a head, rest a r tail⟩

private theorem answer_keeps (k : K) (nm : Slice U8) :
    Keeps (http1.send.end_to_end api k nm) (http1.send.end_to_end (total api) k nm) := by
  refine .bind (.same _) fun _ => .bind (fun r run => ?_) fun _ => .same _
  simp [total, run, settled]

private abbrev options := EndToEnd.Insts.Fictionet_proto_http1Http1FieldMember api

private theorem list_keeps (bytes : Slice U8) (rows : Slice http1.lines.Row) (sender : Bool) :
    ∀ m c valid first open_ bound going,
      Keeps (http1.field.list_loop (options api) bytes rows m sender c valid first open_ bound going)
        (http1.field.list_loop (options (total api)) bytes rows m sender c valid first open_ bound
          going) := by
  apply http1.field.list_loop.fixpoint_induct (options api) bytes rows sender
    (motive := fun f => ∀ m c valid first open_ bound going, Keeps (f m c valid first open_ bound going)
      (http1.field.list_loop (options (total api)) bytes rows m sender c valid first open_ bound going))
  · exact Ok.admissible7 _
  · intro f ih m c valid first open_ bound going
    dsimp only
    rw [http1.field.list_loop.eq_1]
    split
    · refine .bind (.same _) fun _ => .bind (.same _) fun _ => ?_
      split
      · exact ih _ _ _ _ _ _ _
      · refine .bind (.same _) fun _ => ?_
        split
        · exact .bind (.same _) fun _ => ih _ _ _ _ _ _ _
        · split
          · refine .bind (.bind (.same _) fun _ => .bind (.same _) fun _ =>
              .bind (answer_keeps api _ _) fun _ => .same _) fun _ => ih _ _ _ _ _ _ _
          · exact ih _ _ _ _ _ _ _
    · exact .same _

/-- Connection names a field that goes further with either knowledge, or with none. -/
theorem option_keeps {h : Headers} {k : K} {b : Bool}
    (run : Headers.option_end_to_end api h k = ok b) :
    Headers.option_end_to_end (total api) h k = ok b := by
  refine (Keeps.bind (.same _) fun _ => ?_ : Keeps (Headers.option_end_to_end api h k) _) b run
  split
  · exact .same _
  · exact .bind (.bind (.same _) fun _ => list_keeps api _ _ _ _ _ _ _ _ _ _) fun _ => .same _

end Http1EnginePorts.Sender
