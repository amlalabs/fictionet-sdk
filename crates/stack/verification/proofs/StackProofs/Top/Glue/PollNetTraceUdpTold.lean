import StackProofs.Lemmas.RefusedSends
import StackProofs.Top.Glue.PollNetTraceUdpEnds

/-! # Which datagram was too long

IP refuses a datagram of UDP while it holds the SEND, and the socket is told later, in a pull. The report names the socket's row
alone. `UdpTooLongTold` ties the two: each SEND that came back as too long is that of the datagram whose socket was told so, in
order and with the same length. The last one may still wait for its report. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open fictionet_layer_udp (Udp)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The length in a refusal as too long. -/
def tooLongMost : fictionet_interface_datagrams.SendRefusal → Option U32
  | .TooLarge most => some most
  | _ => none

/-- The SENDs of UDP that came back as too long, each with the length that would have gone. -/
def tooLongSends (items : List PublicUdpHistoryItem) : List (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading × U32) :=
  (StackAccept.refusedSends items).filterMap fun (request, why) => (tooLongMost why).map (request, ·)

theorem tooLongSends_more (crossed : List PublicUdpHistoryItem) {items : List PublicUdpHistoryItem}
    (quiet : ∀ why, .unsent why ∉ items) : tooLongSends (crossed ++ items) = tooLongSends crossed := by
  rw [tooLongSends, StackAccept.refusedSends_more crossed quiet, tooLongSends]

/-- The datagrams whose sockets were told that they are too long, each by its number, with the length that was named. -/
def tooLongEnds (ended : List (Nat × UdpOutcome)) : List (Nat × U32) :=
  ended.filterMap fun
    | (id, .reported why) => (tooLongMost why).map (id, ·)
    | _ => none

/-- The SEND `sent` is that of the datagram `told.1`, and its socket is told the length that `sent` names, less the octets of the
datagram's IP options. -/
def TooLongOf (accepted : List PublicUdpOrdinalEntry) (sent : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading × U32)
    (told : Nat × U32) :
    Prop :=
  told.2.val = sent.2.val - sent.1.options.len.val ∧ ∃ entry, accepted[told.1]? = some entry ∧ entry.accepted.Asked sent.1

/-- The report of the datagram `id` is owed, in its own entry or in the native slot alone. -/
def UdpReportOwed (accepted : List PublicUdpOrdinalEntry) (owing : Option Nat) (id : Nat) : Prop :=
  owing = some id ∨ ∃ entry, accepted[id]? = some entry ∧ entry.reportOwed.isSome

/-- Of each SEND that came back as too long the socket was told, or is still to be told, in order. -/
def UdpTooLongTold {UM U P Rows Addr : Type} (u : Udp UM U P Rows Addr) (accepted : List PublicUdpOrdinalEntry) (log : PublicUdpLog)
    (ended : List (Nat × UdpOutcome)) (owing : Option Nat) : Prop :=
  ∃ (crossed : List PublicUdpHistoryItem) (waits : Option (Nat × U32)), PublicUdpCrossing [] log crossed ∧
    List.Forall₂ (TooLongOf accepted) (tooLongSends crossed) (tooLongEnds ended ++ waits.toList) ∧
    u.send_error.bind tooLongMost = waits.map Prod.snd ∧ ∀ told ∈ waits, UdpReportOwed accepted owing told.1

section

variable {UM U P Rows Addr : Type} {u u' : Udp UM U P Rows Addr} {accepted accepted' : List PublicUdpOrdinalEntry}
  {log log' : PublicUdpLog} {ended ends : List (Nat × UdpOutcome)} {owing owing' : Option Nat} {items : List PublicUdpHistoryItem}

/-- A report is owed at one place. -/
theorem UdpReportOwed.unique {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (one : accepted.filterMap PublicUdpOrdinalEntry.reportOwed = refusal.toList) (free : owing.isSome → refusal = none) {a b : Nat}
    (first : UdpReportOwed accepted owing a) (second : UdpReportOwed accepted owing b) : a = b := by
  have noEntry : refusal = none → ∀ (id : Nat) (entry : PublicUdpOrdinalEntry), accepted[id]? = some entry →
      entry.reportOwed.isSome → False := by
    rintro rfl id entry read owed
    have := List.filterMap_eq_nil_iff.mp one entry (List.mem_of_getElem? read)
    rw [this] at owed; cases owed
  rcases first with first | ⟨x, readX, owedX⟩ <;> rcases second with second | ⟨y, readY, owedY⟩
  · exact Option.some.inj (first.symm.trans second)
  · exact (noEntry (free (by rw [first]; rfl)) _ _ readY owedY).elim
  · exact (noEntry (free (by rw [second]; rfl)) _ _ readX owedX).elim
  · by_contra ne
    have two : ∀ {i j : Nat} {x y : PublicUdpOrdinalEntry}, i < j → accepted[i]? = some x → accepted[j]? = some y →
        x.reportOwed.isSome → y.reportOwed.isSome → False := by
      intro i j x y less readX readY owedX owedY
      have whole : 2 ≤ (accepted.filterMap PublicUdpOrdinalEntry.reportOwed).length := by
        rw [← List.take_append_drop j accepted, List.filterMap_append, List.length_append]
        have left : x ∈ accepted.take j := List.mem_of_getElem? ((List.getElem?_take_of_lt less).trans readX)
        have right : y ∈ accepted.drop j := List.mem_of_getElem? (i := 0) (by rw [List.getElem?_drop]; exact readY)
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp owedX
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp owedY
        have := List.length_pos_of_mem (List.mem_filterMap.mpr ⟨x, left, hp⟩)
        have := List.length_pos_of_mem (List.mem_filterMap.mpr ⟨y, right, hq⟩)
        omega
      rw [one] at whole
      cases refusal <;> simp at whole
    rcases Nat.lt_or_gt_of_ne ne with less | less
    · exact two less readX readY owedX owedY
    · exact two less readY readX owedY owedX

theorem TooLongOf.kept {more : List PublicUdpSend} (sends : accepted'.map (·.accepted) = accepted.map (·.accepted) ++ more)
    {sent : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading × U32} {told : Nat × U32} (of_ : TooLongOf accepted sent told) :
    TooLongOf accepted' sent told := by
  obtain ⟨same_, entry, read, asked⟩ := of_
  have here : (accepted'.map (·.accepted))[told.1]? = some entry.accepted := by
    have inside := (List.getElem?_eq_some_iff.mp read).1
    rw [sends, List.getElem?_append_left (by simpa using inside), List.getElem?_map, read]; rfl
  rw [List.getElem?_map] at here
  obtain ⟨entry', read', is_⟩ := Option.map_eq_some_iff.mp here
  exact ⟨same_, entry', read', is_ ▸ asked⟩

/-- The datagrams are the ones accepted, each at its number, however far they came. -/
theorem PublicUdpOrdinalAlignment.numbers {prior after : PublicSourceHistory} {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
    (was : PublicUdpOrdinalAlignment accepted prior tagged) (is_ : PublicUdpOrdinalAlignment accepted' after tagged')
    (sends : after.log.sends = prior.log.sends) : accepted'.map (·.accepted) = accepted.map (·.accepted) :=
  is_.sends.trans (sends.trans was.sends.symm)

/-- Nothing has passed. -/
theorem UdpTooLongTold.start (free : u.send_error = none) : UdpTooLongTold u [] [] [] none :=
  ⟨[], none, .nil, .nil, by rw [free]; rfl, fun _ no => nomatch no⟩

/-- UDP went on by `items`, among them no refusal, and a report that was owed as too long is owed still. -/
theorem UdpTooLongTold.goes (told : UdpTooLongTold u accepted log ended owing)
    (crosses : ∀ {crossed}, PublicUdpCrossing [] log crossed → PublicUdpCrossing [] log' (crossed ++ items))
    (quiet : ∀ why, .unsent why ∉ items) {more : List PublicUdpSend}
    (sends : accepted'.map (·.accepted) = accepted.map (·.accepted) ++ more) (none_ : tooLongEnds ends = [])
    (slot : u'.send_error.bind tooLongMost = u.send_error.bind tooLongMost)
    (stays : (u.send_error.bind tooLongMost).isSome → ∀ id, UdpReportOwed accepted owing id → UdpReportOwed accepted' owing' id) :
    UdpTooLongTold u' accepted' log' (ended ++ ends) owing' := by
  obtain ⟨crossed, waits, below, each, pending, owed⟩ := told
  refine ⟨crossed ++ items, waits, crosses below, ?_, slot.trans pending, fun one here => ?_⟩
  · rw [tooLongSends_more _ quiet, tooLongEnds, List.filterMap_append, ← tooLongEnds, ← tooLongEnds, none_, List.append_nil]
    exact each.imp fun _ _ => TooLongOf.kept sends
  · exact stays (by rw [pending, here]; rfl) _ (owed one here)

/-- UDP went on by `items`, among them no refusal, and each datagram keeps its number and what it owes. -/
theorem UdpTooLongTold.map (told : UdpTooLongTold u accepted log ended owing) (f : PublicUdpOrdinalEntry → PublicUdpOrdinalEntry)
    (keeps : ∀ entry, (f entry).accepted = entry.accepted ∧ (f entry).reportOwed = entry.reportOwed)
    (crosses : ∀ {crossed}, PublicUdpCrossing [] log crossed → PublicUdpCrossing [] log' (crossed ++ items))
    (quiet : ∀ why, .unsent why ∉ items) (slot : u'.send_error = u.send_error) :
    UdpTooLongTold u' (accepted.map f) log' ended owing := by
  have after := told.goes (accepted' := accepted.map f) (owing' := owing) (u' := u') (ends := []) (more := []) crosses quiet
    (by rw [List.map_map, List.append_nil]; exact List.map_congr_left fun entry _ => (keeps entry).1) rfl (by rw [slot])
    fun _ id owed => owed.imp_right fun ⟨entry, read, some_⟩ =>
        ⟨f entry, by rw [List.getElem?_map, read]; rfl, by rwa [(keeps entry).2]⟩
  rwa [List.append_nil] at after

/-- UDP went on by `items`, among them no refusal, and the datagrams are as they were. -/
theorem UdpTooLongTold.passes (told : UdpTooLongTold u accepted log ended owing)
    (crosses : ∀ {crossed}, PublicUdpCrossing [] log crossed → PublicUdpCrossing [] log' (crossed ++ items))
    (quiet : ∀ why, .unsent why ∉ items) (slot : u'.send_error = u.send_error) : UdpTooLongTold u' accepted log' ended owing := by
  simpa using told.map id (fun _ => ⟨rfl, rfl⟩) crosses quiet slot

/-- The slot alone matters of the host. -/
theorem UdpTooLongTold.framed (told : UdpTooLongTold u accepted log ended owing) (slot : u'.send_error = u.send_error) :
    UdpTooLongTold u' accepted log ended owing := by
  unfold UdpTooLongTold at *; rwa [slot]

theorem UdpTooLongTold.ended_nil (told : UdpTooLongTold u accepted log ended owing) :
    UdpTooLongTold u accepted log (ended ++ []) owing := (List.append_nil ended).symm ▸ told

/-- The checks of the sources are new. -/
theorem UdpTooLongTold.source (told : UdpTooLongTold u accepted log ended owing) (g : PublicSourceEntry → PublicSourceEntry) :
    UdpTooLongTold u (accepted.map (.mapSource g)) log ended owing :=
  told.map (items := []) _ (fun _ => ⟨rfl, rfl⟩) (fun below => by rwa [List.append_nil]) (fun _ => List.not_mem_nil) rfl

/-- UDP went on with its report slot empty, by `items` with no refusal. -/
theorem UdpTooLongTold.free (told : UdpTooLongTold u accepted log ended owing) (free : u.send_error = none)
    (crosses : ∀ {crossed}, PublicUdpCrossing [] log crossed → PublicUdpCrossing [] log' (crossed ++ items))
    (quiet : ∀ why, .unsent why ∉ items) (sends : accepted'.map (·.accepted) = accepted.map (·.accepted))
    (none_ : tooLongEnds ends = []) (slot : u'.send_error.bind tooLongMost = none) : UdpTooLongTold u' accepted' log'
        (ended ++ ends) owing' :=
  told.goes crosses quiet (sends.trans (List.append_nil _).symm) none_ (by rw [slot, free]; rfl) fun some_ =>
      by rw [free] at some_; cases some_

/-- UDP names the length that IP names, less the octets of the options. -/
private theorem most_behind (most : U32) (count : U8) :
    (core.num.U32.saturating_sub most (UScalar.cast .U32 (UScalar.cast .Usize count))).val = most.val - count.val := by
  have small : (UScalar.cast .U32 (UScalar.cast .Usize count)).val = count.val := by simp; scalar_tac
  rw [← small]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) most.bv.isLt)

/-- The SEND of the datagram `id` came back, for `why`. -/
theorem UdpTooLongTold.refused (told : UdpTooLongTold u accepted log ended owing) (free : u.send_error = none)
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {why : fictionet_interface_datagrams.SendRefusal}
    (crosses : ∀ {crossed}, PublicUdpCrossing [] log crossed →
      PublicUdpCrossing [] log' (crossed ++ [.down (.request request), .unsent why]))
    (sends : accepted'.map (·.accepted) = accepted.map (·.accepted)) 
    (slot : u'.send_error = some (behindOptions (UScalar.cast .Usize request.options.len) why)) {id : Nat}
    {entry : PublicUdpOrdinalEntry} (read : accepted'[id]? = some entry) (asked : entry.accepted.Asked request)
    (owed : UdpReportOwed accepted' owing' id) : UdpTooLongTold u' accepted' log' ended owing' := by
  obtain ⟨crossed, waits, below, each, pending, -⟩ := told
  obtain rfl : waits = none := by rw [free] at pending; cases waits <;> first | rfl | cases pending
  rw [Option.toList_none, List.append_nil] at each
  have each := each.imp fun _ _ => TooLongOf.kept (accepted' := accepted') (more := []) (by rw [sends, List.append_nil])
  refine ⟨_, (tooLongMost (behindOptions (UScalar.cast .Usize request.options.len) why)).map (id, ·), crosses below, ?_,
      by rw [slot, Option.bind_some, Option.map_map]; exact (Option.map_id' ..).symm,
    fun one here => ?_⟩
  · rw [tooLongSends, StackAccept.refusedSends_append _ _ (by simp), List.filterMap_append]
    refine List.rel_append each ?_
    cases why with
    | TooLarge most => exact .cons ⟨most_behind .., entry, read, asked⟩ .nil
    | _ => exact .nil
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp here); exact owed

/-- The socket of the datagram `id` was told `why`, the report that was owed. -/
theorem UdpTooLongTold.reported (told : UdpTooLongTold u accepted log ended owing) {why : fictionet_interface_datagrams.SendRefusal}
    (was : u.send_error = some why)
    (crosses : ∀ {crossed}, PublicUdpCrossing [] log crossed → PublicUdpCrossing [] log' (crossed ++ items))
    (quiet : ∀ why, .unsent why ∉ items) (sends : accepted'.map (·.accepted) = accepted.map (·.accepted))
    (slot : u'.send_error.bind tooLongMost = none) {id : Nat} (alone : ∀ other, UdpReportOwed accepted owing other → other = id) :
    UdpTooLongTold u' accepted' log' (ended ++ [(id, .reported why)]) owing' := by
  obtain ⟨crossed, waits, below, each, pending, owed⟩ := told
  refine ⟨crossed ++ items, none, crosses below, ?_, slot, fun _ no => nomatch no⟩
  rw [tooLongSends_more _ quiet, tooLongEnds, List.filterMap_append, ← tooLongEnds, Option.toList_none, List.append_nil]
  have same_ : waits.toList = tooLongEnds [(id, .reported why)] := by
    rw [was, Option.bind_some] at pending
    cases waits with
    | none => simp [tooLongEnds, pending]
    | some one =>
      obtain rfl := alone one.1 (owed one rfl)
      simp [tooLongEnds, pending]
  rw [same_] at each
  exact each.imp fun _ _ => TooLongOf.kept (more := []) (by rw [sends, List.append_nil])

end

#print axioms UdpReportOwed.unique
#print axioms UdpTooLongTold.goes
#print axioms UdpTooLongTold.refused
#print axioms UdpTooLongTold.reported

end StackGlue.Poll
