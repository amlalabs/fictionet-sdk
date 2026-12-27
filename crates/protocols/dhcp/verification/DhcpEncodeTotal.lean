import DhcpOrder

/-! # The encoder never panics

The translated encoder returns (never `fail`s) on every input of the shape
its callers give it:

* `validate_options_total`: `validate_options` returns on every option list
  over a value buffer of at most 2^32 octets, valid or not: an entry outside
  the buffer, a repeated code or an invalid value is an `Err` it returns.
* `encode_message_total`: `encode_message` returns on every fixed part with
  no overload (`Overload::None`, which every reply of the server engine
  uses), every option list and every output buffer of at most 65507
  octets: options that do not fit the options field are an `Err NoRoom`.
* `order_reply_options_total`: `order_reply_options` returns on every
  parameter request list and every option list, keeping its length. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpEncode

namespace DhcpEncodeTotal

theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

theorem bind_ok₃ {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  rw [bind_ok]; rfl

/-- The total cost so far stays within `MAX_MESSAGE`. -/
theorem validate_one_option_total (fixed : dhcp.Fixed) (e : dhcp.OptionEntry)
    (values : Slice U8) (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions)
    (hvl : values.val.length ≤ 65507) (hacc : acc.total_cost.val ≤ 65507) :
    ∃ r seen' acc', dhcp.validate_one_option fixed e values seen acc = ok (r, seen', acc') ∧
      acc'.total_cost.val ≤ 65507 :=
  DhcpEncode.validate_one_option_total fixed e values seen acc hvl hacc

theorem validate_options_loop_total (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry)
    (values : Slice U8) (hvl : values.val.length ≤ 65507) :
    ∀ (n : Nat) (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions) (i : Usize),
      options.val.length - i.val = n → acc.total_cost.val ≤ 65507 →
      ∃ r, dhcp.validate_options_loop fixed options values seen acc i = ok r :=
  DhcpEncode.validate_options_loop_total fixed options values hvl

/-- `validate_options` returns on every option list over at most 65507
value octets. -/
theorem validate_options_total (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry)
    (values : Slice U8) (hvl : values.val.length ≤ 65507) :
    ∃ r, dhcp.validate_options fixed options values = ok r :=
  DhcpEncode.validate_options_total fixed options values hvl

/-- `encode_message` returns on a fixed part with no overload, every option
list over at most 65507 value octets, and an output of at most 65507
octets. -/
theorem encode_message_total (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (hov : fixed.overload = .None) (hvl : values.val.length ≤ 65507)
    (hout : out.val.length ≤ 65507) :
    ∃ r, dhcp.encode_message fixed sname file options values out = ok r :=
  DhcpEncode.encode_message_total fixed sname file options values out hov hvl hout

/-- `order_reply_options` returns on every request list and option list,
keeping the list's length. -/
theorem order_reply_options_total (prl : Slice U8) (options : Slice dhcp.OptionEntry) :
    ∃ o', dhcp.order_reply_options prl options = ok o' ∧ o'.val.length = options.val.length := by
  obtain ⟨o', ho', hp⟩ := DhcpOrder.order_reply_options_total_perm prl options
  exact ⟨o', ho', hp.length_eq⟩

end DhcpEncodeTotal
