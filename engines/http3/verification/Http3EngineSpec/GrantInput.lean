import Http3EngineSpec.GrantControl

namespace Http3Engine.Refinement

@[simp] theorem grants_process_frame (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool) :
    grantView (Http3Engine.processFrame c state id row frame duplicates excess repair) = grantView state := by
  unfold Http3Engine.processFrame
  repeat' first
    | rfl
    | simp only [grants_control_frame]
    | simp only [grants_receive_unknown]
    | simp only [grants_message_data]
    | simp only [grants_decode_frame_section]
    | split

@[simp] theorem grants_receive_frame (c : Config) (state : Connection)
    (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    grantView (Http3Engine.receiveFrame c state id frame duplicates excess repair) = grantView state := by
  unfold Http3Engine.receiveFrame
  repeat' first | rfl | simp only [grants_oversized_headers] | simp only [grants_process_frame] | split

@[simp] theorem grants_section_required (c : Config) (state : Connection)
    (id : Nat) (push : Option Nat) (encoded : Nat) :
    grantView (Http3Engine.receiveSectionRequired c state id push encoded) = grantView state := by
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  repeat' first | rfl | split

@[simp] theorem grants_section_prefix (c : Config) (state : Connection)
    (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    grantView (Http3Engine.receiveSectionPrefix c state id push pfx) = grantView state := by
  unfold Http3Engine.receiveSectionPrefix
  repeat' first | rfl | split

@[simp] theorem grants_section_complete (c : Config) (state : Connection)
    (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    grantView (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) = grantView state := by
  unfold Http3Engine.receiveSectionComplete
  repeat' first
    | rfl
    | simp only [grants_oversized_headers]
    | simp only [grants_process_frame]
    | split

@[simp] theorem grants_section_too_large (c : Config) (state : Connection) (id : Nat) :
    grantView (Http3Engine.receiveSectionTooLarge c state id) = grantView state := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · rfl
  · exact grants_oversized_headers c state id _

@[simp] theorem grants_receive_finish (c : Config) (state : Connection) (id : Nat) :
    grantView (Http3Engine.receiveFinish c state id) = grantView state := by
  unfold Http3Engine.receiveFinish
  repeat' first | rfl | simp only [grants_process_finish] | split

@[simp] theorem grants_resume (c : Config) (state : Connection) (id : Nat) (duplicates excess repair : Bool) :
    grantView (Http3Engine.resume c state id duplicates excess repair) = grantView state := by
  unfold Http3Engine.resume
  repeat' first | rfl | simp only [grants_process_frame] | simp only [grants_process_finish] | split

#print axioms grants_process_frame
#print axioms grants_receive_frame
#print axioms grants_section_complete
#print axioms grants_resume

end Http3Engine.Refinement
