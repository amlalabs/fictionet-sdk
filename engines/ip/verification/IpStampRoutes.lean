import IpReassembly4

namespace IpSpec.Interface

open FictionetSpec.Ip

def framedSourceRoutes (position : Nat) (area : List UInt8) : List Ipv4Option :=
  ((frameIpv4Options position area).items.map (fun item => decodeIpv4Option item.2)).filter
    Ipv4Option.isSourceRoute

theorem overwrite_take_before (bytes value : List UInt8) (off count : Nat)
    (before : count ≤ off) (inside : count ≤ bytes.length) :
    (overwrite bytes off value).take count = bytes.take count := by
  unfold overwrite
  rw [List.append_assoc, List.take_append_of_le_length (by simp only [List.length_take]; omega),
    List.take_take, Nat.min_eq_left before]

theorem overwrite_option_shape (bytes value : List UInt8) (off : Nat)
    (before : 2 ≤ off) (inside : off + value.length ≤ bytes.length) :
    (overwrite bytes off value).length = bytes.length ∧
      (overwrite bytes off value).take 2 = bytes.take 2 := by
  exact ⟨overwrite_length bytes value off inside,
    overwrite_take_before bytes value off 2 before (by omega)⟩

theorem stamp_write_shape (bytes value : List UInt8) (off pointer : Nat)
    (before : 2 ≤ off) (inside : off + value.length ≤ bytes.length) (long : 4 ≤ bytes.length) :
    (overwrite (overwrite bytes off value) 2 [UInt8.ofNat pointer]).length = bytes.length ∧
      (overwrite (overwrite bytes off value) 2 [UInt8.ofNat pointer]).take 2 = bytes.take 2 := by
  obtain ⟨length, prefixEq⟩ := overwrite_option_shape bytes value off before inside
  obtain ⟨length', prefixEq'⟩ := overwrite_option_shape (overwrite bytes off value)
    [UInt8.ofNat pointer] 2 (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨length'.trans length, prefixEq'.trans prefixEq⟩

/-- Timestamp processing changes neither the option's framing octets nor its
allocated size. The accepted pointer keeps all writes after those octets. -/
theorem reflect_timestamp_shape (now : Nat) (source bytes : List UInt8)
    (sourceLength : source.length = 4) (kind : byteAt bytes 0 = 68)
    (length : byteAt bytes 1 = bytes.length) (long : 4 ≤ bytes.length)
    (pointer : 5 ≤ byteAt bytes 2) :
    (reflectOption4 now source bytes).length = bytes.length ∧
      (reflectOption4 now source bytes).take 2 = bytes.take 2 := by
  have stampLength : (natBytes 4 (2 ^ 31 + now % 2 ^ 31)).length = 4 := by
    simp [natBytes]
  unfold reflectOption4
  simp only [kind, Nat.reduceEqDiff, ite_false, ite_true, length]
  split
  · split
    · exact overwrite_option_shape bytes _ 3 (by omega) (by simp; omega)
    · exact ⟨rfl, rfl⟩
  · split
    · rename_i room
      exact stamp_write_shape bytes _ (byteAt bytes 2 - 1) _ (by omega)
        (by rw [stampLength]; omega) long
    · split
      · rename_i room
        exact stamp_write_shape bytes _ (byteAt bytes 2 - 1) _ (by omega)
          (by rw [List.length_append, sourceLength, stampLength]; omega) long
      · split
        · rename_i room
          exact stamp_write_shape bytes _ (byteAt bytes 2 + 3) _ (by omega)
            (by rw [stampLength]; omega) long
        · exact ⟨rfl, rfl⟩

theorem timestamp_minimum_mode (position length : Nat) (data : List UInt8) (sending : Bool)
    (clear : ipv4OptionErrors position (.tlv 68 length data) sending = []) :
    4 ≤ length ∧ 5 ≤ byteAt data 0 := by
  unfold ipv4OptionErrors at clear
  simp only [Nat.reduceEqDiff, ite_true] at clear
  split at clear
  · cases clear
  · rename_i long
    have pointer : ¬ byteAt data 0 < 5 := by
      intro short
      simp only [short, ite_true, List.append_assoc, List.cons_append, List.nil_append] at clear
      cases clear
    omega

theorem timestamp_minimum (position length : Nat) (data : List UInt8)
    (clear : ipv4OptionErrors position (.tlv 68 length data) = []) :
    4 ≤ length ∧ 5 ≤ byteAt data 0 := timestamp_minimum_mode position length data false clear

/-- Framing a complete type/length option followed by more options keeps
its exact data and continues at its declared end. -/
private theorem frame_tlv_details (position : Nat) (kind length : UInt8) (data rest : List UInt8)
    (notEnd : kind.toNat ≠ 0) (notNop : kind.toNat ≠ 1)
    (minimum : 2 ≤ length.toNat) (size : data.length = length.toNat - 2) :
    frameIpv4Options position (kind :: length :: (data ++ rest)) =
      { frameIpv4Options (position + length.toNat) rest with
        items := (position, .tlv kind.toNat length.toNat data) ::
          (frameIpv4Options (position + length.toNat) rest).items } := by
  have fits : ¬ (length.toNat < 2 ∨ length.toNat - 2 > (data ++ rest).length) := by
    simp only [List.length_append]
    omega
  rw [frameIpv4Options.eq_def]
  simp only [notEnd, notNop, ite_false, fits]
  rw [← size, List.take_left, List.drop_left]

private theorem frame_tlv_append (position : Nat) (kind length : UInt8) (data rest : List UInt8)
    (notEnd : kind.toNat ≠ 0) (notNop : kind.toNat ≠ 1)
    (minimum : 2 ≤ length.toNat) (size : data.length = length.toNat - 2) :
    (frameIpv4Options position (kind :: length :: (data ++ rest))).items =
      (position, .tlv kind.toNat length.toNat data) ::
        (frameIpv4Options (position + length.toNat) rest).items ∧
    (frameIpv4Options position (kind :: length :: (data ++ rest))).error =
      (frameIpv4Options (position + length.toNat) rest).error := by
  have details := frame_tlv_details position kind length data rest notEnd notNop minimum size
  have items := congrArg OptionFraming.items details
  have errors := congrArg OptionFraming.error details
  exact ⟨items, errors⟩

private theorem frame_nop_details (position : Nat) (kind : UInt8) (rest : List UInt8)
    (nop : kind.toNat = 1) :
    frameIpv4Options position (kind :: rest) =
      { frameIpv4Options (position + 1) rest with
        items := (position, .single 1) :: (frameIpv4Options (position + 1) rest).items } := by
  rw [frameIpv4Options.eq_def]
  simp only [nop, Nat.reduceEqDiff, ite_false, ite_true]

theorem frame_nop (position : Nat) (kind : UInt8) (rest : List UInt8) (nop : kind.toNat = 1) :
    (frameIpv4Options position (kind :: rest)).items =
      (position, .single 1) :: (frameIpv4Options (position + 1) rest).items ∧
    (frameIpv4Options position (kind :: rest)).error =
      (frameIpv4Options (position + 1) rest).error := by
  rw [frameIpv4Options.eq_def]
  simp only [nop, Nat.reduceEqDiff, ite_false, ite_true]
  constructor <;> trivial

theorem option_two_octets (bytes : List UInt8) (kind length : UInt8)
    (prefixEq : bytes.take 2 = [kind, length]) : bytes = kind :: length :: bytes.drop 2 := by
  have parts := List.take_append_drop 2 bytes
  rw [prefixEq] at parts
  exact parts.symm

/-- Stamping timestamps preserves the complete semantic source-route list.
The proof follows the same option boundaries as the accepted framing. -/
def reflectedRawOption (now : Nat) (source : List UInt8) : RawOption → RawOption
  | .single kind => .single kind
  | .tlv kind length data => .tlv kind length
      ((reflectOption4 now source ([UInt8.ofNat kind, UInt8.ofNat length] ++ data)).drop 2)

def StampedItem (now : Nat) (source : List UInt8) (before after : Nat × RawOption) : Prop :=
  before.1 = after.1 ∧ (after.2 = before.2 ∨ after.2 = reflectedRawOption now source before.2)

theorem stampArea_details (now : Nat) (source : List UInt8) (sourceLength : source.length = 4)
    (area : List UInt8) (position fuel : Nat) (fresh sending : Bool) (enough : area.length ≤ fuel)
    (framed : (frameIpv4Options position area).error = none)
    (clear : ∀ item ∈ (frameIpv4Options position area).items,
      ipv4OptionErrors item.1 item.2 sending = []) :
    (stampArea now (some source) fresh fuel area).length = area.length ∧
    (frameIpv4Options position (stampArea now (some source) fresh fuel area)).error = none ∧
    framedSourceRoutes position (stampArea now (some source) fresh fuel area) =
      framedSourceRoutes position area ∧
    (∀ item ∈ (frameIpv4Options position (stampArea now (some source) fresh fuel area)).items,
      ∃ original ∈ (frameIpv4Options position area).items, StampedItem now source original item) ∧
    (frameIpv4Options position (stampArea now (some source) fresh fuel area)).padding =
      (frameIpv4Options position area).padding := by
  match area with
  | [] => simp [stampArea, framedSourceRoutes, frameIpv4Options]
  | kind :: rest =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      rw [stampArea.eq_def]
      by_cases ending : kind.toNat = 0
      · have unchanged : ∀ item ∈ (frameIpv4Options position (kind :: rest)).items,
            ∃ original ∈ (frameIpv4Options position (kind :: rest)).items,
              StampedItem now source original item := by
          intro item member
          exact ⟨item, member, rfl, Or.inl rfl⟩
        simpa only [ending, ite_true, true_and, and_true] using And.intro framed unchanged
      · by_cases nop : kind.toNat = 1
        · have beforeFrame := frame_nop position kind rest nop
          have tailFrame : (frameIpv4Options (position + 1) rest).error = none :=
            beforeFrame.2.symm.trans framed
          have tailClear : ∀ item ∈ (frameIpv4Options (position + 1) rest).items,
              ipv4OptionErrors item.1 item.2 sending = [] := by
            intro item member
            exact clear item (by rw [beforeFrame.1]; exact List.mem_cons_of_mem _ member)
          obtain ⟨length, sound, routes, provenance, padding⟩ := stampArea_details now source sourceLength rest
            (position + 1) fuel fresh sending (by simpa using enough) tailFrame tailClear
          simp only [nop, Nat.reduceEqDiff, ite_true, ite_false]
          refine ⟨by simp [length], ?_, ?_, ?_, ?_⟩
          · exact (frame_nop position kind _ nop).2.trans sound
          · unfold framedSourceRoutes
            rw [(frame_nop position kind _ nop).1, beforeFrame.1]
            simpa only [framedSourceRoutes, List.map_cons, List.filter_cons, decodeIpv4Option,
              Ipv4Option.isSourceRoute, Bool.false_eq_true, ite_false] using routes
          · intro item member
            rw [(frame_nop position kind _ nop).1] at member
            rcases List.mem_cons.mp member with same | later
            · cases same
              exact ⟨(position, .single 1), by rw [beforeFrame.1]; exact List.mem_cons_self,
                rfl, Or.inl rfl⟩
            · obtain ⟨original, originalMember, related⟩ := provenance item later
              exact ⟨original, by rw [beforeFrame.1]; exact List.mem_cons_of_mem _ originalMember,
                related⟩
          · exact (congrArg OptionFraming.padding (frame_nop_details position kind _ nop)).trans
              (padding.trans (congrArg OptionFraming.padding (frame_nop_details position kind rest nop)).symm)
        · simp only [ending, nop, ite_false]
          cases rest with
          | nil => simp [frameIpv4Options, ending, nop] at framed
          | cons length data =>
            by_cases malformed : length.toNat < 2 ∨ length.toNat - 2 > data.length
            · rw [frameIpv4Options.eq_def] at framed
              simp only [ending, nop, ite_false, malformed, ite_true] at framed
              cases framed
            · have minimum : 2 ≤ length.toNat := by omega
              let body := data.take (length.toNat - 2)
              let tail := data.drop (length.toNat - 2)
              let original := kind :: length :: body
              let changed := if kind.toNat = 68 ∧ (fresh = false ∨ byteAt original 2 = 5) then
                reflectOption4 now source original else original
              have bodyLength : body.length = length.toNat - 2 := by
                simp only [body, List.length_take]
                omega
              have originalLength : original.length = length.toNat := by
                simp only [original, List.length_cons, bodyLength]
                omega
              have bodyParts : body ++ tail = data := List.take_append_drop _ _
              have originalFrame := frame_tlv_append position kind length body tail ending nop minimum bodyLength
              have originalPadding := congrArg OptionFraming.padding
                (frame_tlv_details position kind length body tail ending nop minimum bodyLength)
              rw [bodyParts] at originalFrame
              rw [bodyParts] at originalPadding
              have tailFrame : (frameIpv4Options (position + length.toNat) tail).error = none :=
                originalFrame.2.symm.trans framed
              have optionClear : ipv4OptionErrors position (.tlv kind.toNat length.toNat body) sending = [] := by
                exact clear (position, .tlv kind.toNat length.toNat body) (by
                  rw [originalFrame.1]
                  exact List.mem_cons_self)
              have tailClear : ∀ item ∈ (frameIpv4Options (position + length.toNat) tail).items,
                  ipv4OptionErrors item.1 item.2 sending = [] := by
                intro item member
                apply clear
                rw [originalFrame.1]
                exact List.mem_cons_of_mem _ member
              have tailRoom : tail.length ≤ fuel := by
                simp only [tail, List.length_drop]
                simp only [List.length_cons] at enough
                omega
              obtain ⟨tailLength, tailSound, tailRoutes, tailProvenance, tailPadding⟩ :=
                stampArea_details now source sourceLength tail
                (position + length.toNat) fuel fresh sending tailRoom tailFrame tailClear
              have changedShape : changed.length = length.toNat ∧ changed.take 2 = [kind, length] := by
                by_cases stamping : kind.toNat = 68 ∧ (fresh = false ∨ byteAt original 2 = 5)
                · have timestamp := stamping.1
                  obtain ⟨minLen, pointer⟩ := timestamp_minimum_mode position length.toNat body sending (by
                    simpa only [timestamp] using optionClear)
                  have kindByte : byteAt original 0 = 68 := by simp [original, byteAt, timestamp]
                  have lengthByte : byteAt original 1 = original.length := by
                    simp [original, byteAt, originalLength]
                  have pointerByte : 5 ≤ byteAt original 2 := by simpa [original, byteAt] using pointer
                  obtain ⟨preserves, prefixEq⟩ := reflect_timestamp_shape now source original sourceLength
                    kindByte lengthByte (by omega) pointerByte
                  simp only [changed, stamping]
                  exact ⟨preserves.trans originalLength, prefixEq.trans (by simp [original])⟩
                · simp [changed, stamping, original, originalLength]
              have changedParts := option_two_octets changed kind length changedShape.2
              have changedBodyLength : (changed.drop 2).length = length.toNat - 2 := by
                simp only [List.length_drop, changedShape.1]
              have changedFrame := frame_tlv_append position kind length (changed.drop 2)
                (stampArea now (some source) fresh fuel tail) ending nop minimum changedBodyLength
              change (frameIpv4Options position
                  ((kind :: length :: changed.drop 2) ++ stampArea now (some source) fresh fuel tail)).items = _ ∧
                (frameIpv4Options position
                  ((kind :: length :: changed.drop 2) ++ stampArea now (some source) fresh fuel tail)).error = _
                at changedFrame
              rw [← changedParts] at changedFrame
              have changedPadding := congrArg OptionFraming.padding
                (frame_tlv_details position kind length (changed.drop 2)
                  (stampArea now (some source) fresh fuel tail) ending nop minimum changedBodyLength)
              change (frameIpv4Options position
                  ((kind :: length :: changed.drop 2) ++ stampArea now (some source) fresh fuel tail)).padding = _
                at changedPadding
              rw [← changedParts] at changedPadding
              simp only [Option.isSome_some, Option.getD_some, true_or, true_and]
              change (changed ++ stampArea now (some source) fresh fuel tail).length =
                  (kind :: length :: data).length ∧
                (frameIpv4Options position (changed ++ stampArea now (some source) fresh fuel tail)).error = none ∧
                framedSourceRoutes position (changed ++ stampArea now (some source) fresh fuel tail) =
                  framedSourceRoutes position (kind :: length :: data) ∧
                (∀ item ∈ (frameIpv4Options position (changed ++ stampArea now (some source) fresh fuel tail)).items,
                  ∃ original ∈ (frameIpv4Options position (kind :: length :: data)).items,
                    StampedItem now source original item) ∧
                (frameIpv4Options position (changed ++ stampArea now (some source) fresh fuel tail)).padding =
                  (frameIpv4Options position (kind :: length :: data)).padding
              refine ⟨?_, changedFrame.2.trans tailSound, ?_, ?_, ?_⟩
              · rw [List.length_append, changedShape.1, tailLength]
                simp only [tail, List.length_drop, List.length_cons]
                omega
              · unfold framedSourceRoutes at tailRoutes ⊢
                rw [changedFrame.1, originalFrame.1]
                simp only [List.map_cons, List.filter_cons]
                by_cases timestamp : kind.toNat = 68
                · simpa [timestamp, decodeIpv4Option, Ipv4Option.isSourceRoute] using tailRoutes
                · have unchanged : changed = original := by simp [changed, timestamp]
                  have bodyEq : changed.drop 2 = body := by simp [unchanged, original]
                  rw [bodyEq, tailRoutes]
              · intro item member
                rw [changedFrame.1] at member
                rcases List.mem_cons.mp member with same | later
                · cases same
                  refine ⟨(position, .tlv kind.toNat length.toNat body), ?_, rfl, ?_⟩
                  · rw [originalFrame.1]; exact List.mem_cons_self
                  · by_cases stamping : kind.toNat = 68 ∧ (fresh = false ∨ byteAt original 2 = 5)
                    · right
                      simp only [reflectedRawOption, UInt8.ofNat_toNat]
                      rw [show changed = reflectOption4 now source original from by simp [changed, stamping]]
                      rfl
                    · left
                      simp only [changed, stamping, ite_false, original, List.drop_succ_cons,
                        List.drop_zero]
                · obtain ⟨original, originalMember, related⟩ := tailProvenance item later
                  exact ⟨original, by rw [originalFrame.1]; exact List.mem_cons_of_mem _ originalMember,
                    related⟩
              · exact changedPadding.trans (tailPadding.trans originalPadding.symm)
termination_by fuel
decreasing_by
  all_goals omega

theorem stampArea_routes_provenance (now : Nat) (source : List UInt8) (sourceLength : source.length = 4)
    (area : List UInt8) (position fuel : Nat) (fresh sending : Bool) (enough : area.length ≤ fuel)
    (framed : (frameIpv4Options position area).error = none)
    (clear : ∀ item ∈ (frameIpv4Options position area).items,
      ipv4OptionErrors item.1 item.2 sending = []) :
    (stampArea now (some source) fresh fuel area).length = area.length ∧
    (frameIpv4Options position (stampArea now (some source) fresh fuel area)).error = none ∧
    framedSourceRoutes position (stampArea now (some source) fresh fuel area) =
      framedSourceRoutes position area ∧
    ∀ item ∈ (frameIpv4Options position (stampArea now (some source) fresh fuel area)).items,
      ∃ original ∈ (frameIpv4Options position area).items, StampedItem now source original item := by
  obtain ⟨length, sound, routes, provenance, _⟩ := stampArea_details now source sourceLength area
    position fuel fresh sending enough framed clear
  exact ⟨length, sound, routes, provenance⟩

theorem stampArea_routes_mode (now : Nat) (source : List UInt8) (sourceLength : source.length = 4)
    (area : List UInt8) (position fuel : Nat) (fresh sending : Bool) (enough : area.length ≤ fuel)
    (framed : (frameIpv4Options position area).error = none)
    (clear : ∀ item ∈ (frameIpv4Options position area).items,
      ipv4OptionErrors item.1 item.2 sending = []) :
    (stampArea now (some source) fresh fuel area).length = area.length ∧
    (frameIpv4Options position (stampArea now (some source) fresh fuel area)).error = none ∧
    framedSourceRoutes position (stampArea now (some source) fresh fuel area) =
      framedSourceRoutes position area := by
  obtain ⟨length, sound, routes, _⟩ := stampArea_routes_provenance now source sourceLength area
    position fuel fresh sending enough framed clear
  exact ⟨length, sound, routes⟩

theorem stampArea_routes (now : Nat) (source : List UInt8) (sourceLength : source.length = 4)
    (area : List UInt8) (position fuel : Nat) (enough : area.length ≤ fuel)
    (framed : (frameIpv4Options position area).error = none)
    (clear : ∀ item ∈ (frameIpv4Options position area).items,
      ipv4OptionErrors item.1 item.2 = []) :
    (stampArea now (some source) false fuel area).length = area.length ∧
    (frameIpv4Options position (stampArea now (some source) false fuel area)).error = none ∧
    framedSourceRoutes position (stampArea now (some source) false fuel area) =
      framedSourceRoutes position area :=
  stampArea_routes_mode now source sourceLength area position fuel false false enough framed clear

theorem stampHeader4_routes (now : Nat) (source h : List UInt8)
    (sourceLength : source.length = 4) (long : 20 ≤ h.length)
    (exactHeader : h.length = v4Ihl h * 4)
    (accepted : optionFault h.length (h.drop 20) 20 = none) :
    let stamped := stampHeader4 now (some source) h
    stamped.length = h.length ∧ stamped.take 20 = h.take 20 ∧ header4 stamped = stamped ∧
      (frameIpv4Options 20 (stamped.drop 20)).error = none ∧
      framedSourceRoutes 20 (stamped.drop 20) = framedSourceRoutes 20 (h.drop 20) := by
  dsimp only
  obtain ⟨framed, opts, interpreted⟩ := (optionFault_none_iff h.length 20 _).mp accepted
  have clear := Reassembly4.interpretAll_ok _ _ interpreted
  obtain ⟨size, sound, routes⟩ := stampArea_routes now source sourceLength (h.drop 20) 20 h.length
    (by simp only [List.length_drop]; omega) framed (by
      intro item member
      exact clear item.1 item.2 member)
  have fixedLength : (h.take 20).length = 20 := by simp only [List.length_take]; omega
  have stampedLength : (stampHeader4 now (some source) h).length = h.length := by
    simp only [stampHeader4, List.length_append, fixedLength, size, List.length_drop]
    omega
  have fixed : (stampHeader4 now (some source) h).take 20 = h.take 20 := by
    unfold stampHeader4
    exact List.take_left' fixedLength
  have options : (stampHeader4 now (some source) h).drop 20 =
      stampArea now (some source) false h.length (h.drop 20) := by
    unfold stampHeader4
    exact List.drop_left' fixedLength
  have first : byteAt (stampHeader4 now (some source) h) 0 = byteAt h 0 := by
    have same := congrArg (fun bytes => byteAt bytes 0) fixed
    simpa only [byteAt, List.getElem?_take, Nat.zero_lt_succ, ite_true] using same
  have ihl : v4Ihl (stampHeader4 now (some source) h) = v4Ihl h := by
    simp only [v4Ihl, first]
  refine ⟨stampedLength, fixed, ?_, ?_, ?_⟩
  · unfold header4
    rw [ihl, ← exactHeader, ← stampedLength, List.take_length]
  · rw [options]
    exact sound
  · rw [options]
    exact routes

#print axioms reflect_timestamp_shape
#print axioms stampArea_routes
#print axioms stampArea_routes_mode
#print axioms stampArea_details
#print axioms stampArea_routes_provenance
#print axioms stampHeader4_routes

end IpSpec.Interface
