import Http2EngineSpec.HighWater
import Http2EngineSpec.Refines

namespace Http2Spec.HighWater

theorem update {before next : Connection} {out : Output} {guard : Bool}
    {id : Nat} {stream : Stream} (mono : Mono before next) :
    Mono before (if guard then (out, next) else (out, Put next id stream)).2 := by
  split
  · exact mono
  · exact mono.put id stream

theorem put_if {before next : Connection} {out : Output} {guard : Bool}
    {id : Nat} {stream : Stream} (mono : Mono before next) :
    Mono before (if guard then (out, Put next id stream) else (out, next)).2 := by
  split
  · exact mono.put id stream
  · exact mono

theorem semanticHeaders (choice : Choice) (c : Connection) (id : Nat) (last : Bool)
    (fields : Fields) : Mono c (SemanticHeaders choice c id last fields).2 := by
  cases fields <;> simp only [SemanticHeaders]
  all_goals try exact malformedHeaders choice c id last
  case request head connect length =>
    apply branch <;> intro _
    · exact malformedHeaders choice c id last
    · apply update
      cases length with
      | none => exact handleFrame choice c .receive id (.headers last)
      | some size => exact sized choice c id last size
  case response status length =>
    apply branch <;> intro _
    · exact malformedHeaders choice c id last
    apply branch <;> intro _
    · exact informational choice c id last status
    apply update
    apply branch <;> intro _
    · exact handleFrame choice c .receive id (.headers last)
    · cases length with
      | none => exact handleFrame choice c .receive id (.headers last)
      | some size => exact sized choice c id last size
  case trailers pseudo =>
    apply branch <;> intro _
    · exact malformedHeaders choice c id last
    · exact handleFrame choice c .receive id (.headers last)

theorem sendHeaders (c : Connection) (id : Nat) (last : Bool) (fields : Fields) :
    Mono c (SendHeaders c id last fields).2 := by
  have send (length : Option Nat) (empty tunnel : Bool) :
      Mono c (if (last && !empty && !tunnel && length.any (· != 0)) then ({}, c) else
        let (out, next) := HandleFrame {} c .send id (.headers last)
        if out.wire.isEmpty then (out, next) else
          (out, Put next id { Lookup next id with
            sendDeclared := if empty || tunnel then none else length
            sendNoContent := empty, tunnel := tunnel })).2 := by
    apply branch <;> intro _
    · exact Mono.refl c
    · have mono := handleFrame {} c .send id (.headers last)
      cases result : HandleFrame {} c .send id (.headers last) with
      | mk out next =>
        rw [result] at mono
        exact update mono
  cases fields <;> simp only [SendHeaders]
  all_goals try exact Mono.refl c
  case request head connect length =>
    apply branch <;> intro _
    · exact Mono.refl c
    · apply update
      exact send length false false
  case response status length =>
    apply branch <;> intro _
    · exact Mono.refl c
    apply branch <;> intro _
    · apply branch <;> intro _
      · exact Mono.refl c
      · exact handleFrame {} c .send id (.interim status)
    apply branch <;> intro _
    · exact Mono.refl c
    · exact send length
        (!((Lookup c id).connectRequested && status < 300) &&
          ((Lookup c id).headRequested || status == 204 || status == 304))
        ((Lookup c id).connectRequested && status < 300)
  case trailers pseudo =>
    apply branch <;> intro _
    · exact Mono.refl c
    · exact handleFrame {} c .send id (.headers last)

theorem complete (choice : Choice) (c : Connection) (id : Nat) (block : Block)
    (fields : Fields) : Mono c (Complete choice c id block fields).2 := by
  cases block <;> cases fields <;> simp only [Complete]
  all_goals try first
    | exact Mono.refl c
    | exact handleFrame choice c .receive id _
    | exact sized choice c id _ _
    | exact informational choice c id _ _
    | exact malformedHeaders choice c id _
    | exact malformedPromise choice c id _
    | exact semanticHeaders choice c id _ _
  apply branch <;> intro _
  · exact malformedPromise choice c id _
  · apply put_if
    exact handleFrame choice c .receive id _

theorem complete_clears_block (choice : Choice) (c : Connection) (id : Nat)
    (block : Block) (fields : Fields) :
    Mono c (Complete choice { c with block := none } id block fields).2 :=
  complete choice { c with block := none } id block fields

theorem assemble (choice : Choice) (c : Connection) (direction : Direction)
    (id : Nat) (message : Message) : Mono c (Assemble choice c direction id message).2 := by
  have mono := Mono.refl c
  unfold Assemble
  apply branch <;> intro _
  · exact handleFrame {} c direction id message
  · cases block : c.block <;> cases message <;> dsimp only
    all_goals repeat' first
      | exact mono
      | exact mono.reset _ _ _
      | exact informational choice c id _ _
      | exact handleFrame choice c .receive id _
      | exact complete choice c id _ _
      | exact complete_clears_block choice c id _ _
      | (apply branch <;> intro _)
      | split

theorem sizeError (choice : Choice) (c : Connection) (id : Nat) (fault : SizeFault) :
    Mono c (SizeError choice c id fault).2 := by
  have mono := Mono.refl c
  unfold SizeError
  dsimp only
  all_goals repeat' first
    | exact mono.fail _
    | exact ((mono.debit .receive _).discard _).reset _ _ _
    | exact ((mono.debit .receive _).discard _).put id _
    | (apply branch <;> intro _)

set_option maxHeartbeats 2000000 in
/-- Every normalized kernel input preserves each initiator's high-water
    mark, including errors, discarded frames and stream retirement races. -/
theorem advance (choice : Choice) (c : Connection) (input : Http2Spec.Input) :
    Mono c (Advance choice c input).2 := by
  classical
  have mono := Mono.refl c
  unfold Advance
  apply branch <;> intro _
  · exact mono
  · cases input <;> dsimp only
    all_goals repeat' first
      | exact mono
      | exact mono.reset _ _ _
      | exact assemble choice c _ _ _
      | exact assemble choice { c with prefaceReceived := true } _ _ _
      | exact sizeError choice c _ _
      | exact sendHeaders c _ _ _
      | (apply branch <;> intro _)
      | split

#print axioms semanticHeaders
#print axioms complete
#print axioms assemble
#print axioms advance

end Http2Spec.HighWater
