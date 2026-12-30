import DnsName.Top.TextBuffer
import DnsName.Top.TextAnswer

open Aeneas Aeneas.Std Result fictionet_engine_dns
open Dns.NameText

set_option autoImplicit false

namespace DnsName.Text

namespace Written

variable {a : Array U8 255#usize} {start stop pos : Nat} {d : Dns.Name}
    {l : Dns.Label} {s : Slice U8} {len : U8}

theorem empty_iff (h : Written a start stop pos d l) :
    l = [] ↔ stop = start + 1 := by
  simp [h.count]

theorem first_label (h : Written a start stop pos d l) :
    d = [] ↔ start = 0 := by
  rw [h.index]
  cases d <;> simp [body]

theorem lone_dot (h : Written a start stop pos d l) (length : s.length = 1)
    (inside : pos < s.length) :
    Answer d l (46 :: rest s (pos + 1)) (.Ok names.Name.ROOT) := by
  obtain ⟨rfl, rfl⟩ := h.initial.mp (by omega)
  have empty : rest s (pos + 1) = [] := by
    rw [← List.length_eq_zero_iff, rest_length]
    omega
  rw [empty]
  apply Answer.accept .root (by simp [Dns.Name.Valid, Dns.Name.wireLength])
  · unfold wire names.Name.ROOT
    simp only [Array.repeat_val]
    rfl
  · intro m w
    exact (w.separator.resolve_right (by simp)).2.2.2

theorem extra_dot (h : Written a start stop pos d l) (length : s.length ≠ 1)
    (inside : pos < s.length) (empty : stop = start + 1) :
    Answer d l (46 :: rest s (pos + 1)) (.Err .EmptyLabel) := by
  apply Answer.refuse
  intro _ w _
  obtain ⟨dd, ll, noMore, _⟩ :=
    w.separator.resolve_right (fun other => other.1 (h.empty_iff.mpr empty))
  have := h.initial.mpr ⟨dd, ll⟩
  have := rest_length s (pos + 1)
  rw [noMore, List.length_nil] at this
  omega

theorem last (h : Written a start stop pos d l) (some_ : start + 1 < stop)
    (size : len.val = stop + 1) : Answer d l [] (.Ok { len, wire := a }) := by
  have ne := mt h.empty_iff.mp (by omega)
  refine Answer.accept (.last ne) (h.valid ne) ?_ (fun m w =>
    (w.eof.resolve_left (fun e => ne e.1)).2)
  change octets (a.val.take len.val) = _
  rw [size]
  exact h.close ne

theorem empty (h : Written a start stop pos d l) (none : stop = start + 1)
    (first : start = 0) : Answer d l [] (.Err .EmptyLabel) := by
  apply Answer.refuse
  intro _ w _
  obtain ⟨_, ne, _⟩ := w.eof.resolve_right (fun last => last.1 (h.empty_iff.mpr none))
  exact ne (h.first_label.mpr first)

theorem trailing (h : Written a start stop pos d l) (none : stop = start + 1)
    (earlier : start ≠ 0) (size : len.val = stop) :
    Answer d l [] (.Ok { len, wire := a }) := by
  obtain rfl := h.empty_iff.mpr none
  refine Answer.accept (.closed (mt h.first_label.mp earlier)) ⟨h.labels, ?_⟩ ?_
    (fun m w => (w.eof.resolve_right (by simp)).2.2)
  · rw [Dns.NameText.size, ← h.index, ← none]
    exact h.opened.inside
  · change octets (a.val.take len.val) = _
    rw [size, h.bytes]
    rfl

end Written

end DnsName.Text
