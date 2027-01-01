import FictionetLayerIp
import CodecMeaning

/-! # `header_to`, the one place proofs read it

`header_to` turns the next hop a send found into the header it gets. With
no next hop the send is refused (`NoRoute`); a payload over `most` is
refused (`TooLarge`); otherwise the frame goes toward the hop, asks for the
header's length plus the payload, carries the send's traffic class, and
asks the link for a least length of zero.

`header_to_effect` states a run as `HeaderToRun`. It is the only proof that
unfolds `header_to`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- What `header_to send len most hop` answers. -/
inductive HeaderToRun (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (len : Usize)
    (most : U32) : Option fictionet_core.addresses.Address →
    fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal → Prop
  /-- No next hop: refused. -/
  | noRoute : HeaderToRun send len most none (.Never .NoRoute)
  /-- A payload over `most`: refused. -/
  | tooLarge {nextHop : fictionet_core.addresses.Address} (over : send.payload > most) :
      HeaderToRun send len most (some nextHop) (.Never (.TooLarge most))
  /-- The header toward the hop, for the header's length plus the payload. -/
  | now {nextHop : fictionet_core.addresses.Address} {headerBytes bytes : U32}
      (within : ¬ send.payload > most)
      (length : fictionet_interface_datagrams.length len = ok headerBytes)
      (sum : headerBytes + send.payload = ok bytes) :
      HeaderToRun send len most (some nextHop)
        (.Now { len, requested := { next_hop := nextHop, bytes, tos := send.tos },
                least := 0#usize })

theorem header_to_to_run {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {len : Usize}
    {most : U32} {hop : Option fictionet_core.addresses.Address}
    {r : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    (h : header_to send len most hop = ok r) : HeaderToRun send len most hop r := by
  unfold header_to at h
  cases hop with
  | none =>
    simp only [ok.injEq] at h
    subst h
    exact .noRoute
  | some nextHop =>
    dsimp only at h
    by_cases over : send.payload > most
    · simp only [over, ↓reduceIte, ok.injEq] at h
      subst h
      exact .tooLarge over
    · simp only [over, ↓reduceIte] at h
      obtain ⟨headerBytes, length, h⟩ := CodecMeaning.bind_eq_ok h
      obtain ⟨bytes, sum, h⟩ := CodecMeaning.bind_eq_ok h
      simp only [ok.injEq] at h
      subst h
      exact .now over length sum

theorem header_to_of_run {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {len : Usize}
    {most : U32} {hop : Option fictionet_core.addresses.Address}
    {r : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    (run : HeaderToRun send len most hop r) : header_to send len most hop = ok r := by
  cases run with
  | noRoute => unfold header_to; rfl
  | tooLarge over => unfold header_to; simp only [over, ↓reduceIte]
  | now within length sum => unfold header_to; simp only [within, ↓reduceIte, length, sum, bind_ok]

theorem header_to_effect (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (len : Usize)
    (most : U32) (hop : Option fictionet_core.addresses.Address)
    (r : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal) :
    header_to send len most hop = ok r ↔ HeaderToRun send len most hop r :=
  ⟨header_to_to_run, header_to_of_run⟩

end IpEffect
