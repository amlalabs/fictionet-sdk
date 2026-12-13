import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Cookie.Tag

/-!
# Segments the confirm hook never seats

`open_cookie_listener` seats only for a segment with ACK set and SYN and RST
clear (`confirmBits flags = ACK`). A segment without ACK (a SYN, say), or with
RST, is never a confirmation.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieListenSplit

/-- A segment without ACK is not a confirmation. -/
theorem confirmBits_ne_of_no_ack {flags : U8} (noAck : (flags &&& arrive.ACK) = 0#u8) :
    TcpEffect.confirmBits flags ≠ arrive.ACK := by
  intro bits
  have ack := (TcpLayerCookieTag.ack_only_flags flags bits).1
  have test := TcpLayerArrive.has_ack flags
  rw [TcpLayerHas.has_eq, noAck] at test
  rw [← (Result.ok_injective test)] at ack
  exact absurd ack (by decide)

/-- A segment with RST is not a confirmation. -/
theorem confirmBits_ne_of_rst {flags : U8} (rst : (flags &&& arrive.RST) ≠ 0#u8) :
    TcpEffect.confirmBits flags ≠ arrive.ACK := by
  intro bits
  have noRst := (TcpLayerCookieTag.ack_only_flags flags bits).2.2
  have test := TcpLayerArrive.has_rst flags
  rw [TcpLayerHas.has_eq, bne_iff_ne.mpr rst, noRst] at test
  cases Result.ok_injective test

/-- A segment with SYN is not a confirmation. -/
theorem confirmBits_ne_of_syn {flags : U8} (syn : ((flags &&& arrive.SYN) != 0#u8) = true) :
    TcpEffect.confirmBits flags ≠ arrive.ACK := by
  intro bits
  have noSyn := (TcpLayerCookieTag.ack_only_flags flags bits).2.1
  have test := TcpLayerArrive.has_syn flags
  rw [TcpLayerHas.has_eq, syn, noSyn] at test
  cases Result.ok_injective test

/-- A confirmation carries no SYN. -/
theorem noSyn_of_confirmBits {flags : U8} (bits : TcpEffect.confirmBits flags = arrive.ACK) :
    flags &&& arrive.SYN = 0#u8 := by
  by_contra syn
  exact confirmBits_ne_of_syn (bne_iff_ne.mpr syn) bits

end TcpLayerCookieListenSplit
