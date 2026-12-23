import LinkLayer.Effect.Discovery.OweParameters

/-! # The router report `Link::pull_owed` retries after a pop

If the pop made room under the ordinary notice limit, the link retries the
router report when the selected router differs from the one last reported. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The native router report retry after a notice pop. -/
def retryAfterPop (before popped : Link M A N O N6 R6 D6 Ow OU) :
    Result (Link M A N O N6 R6 D6 Ow OU) :=
  if before.owed_up_len = before.upward_notices then do
    let (medium, ethernet) ← match before.medium with
      | .Ethernet => ok (Medium.Ethernet, true)
      | .Ip => ok (Medium.Ip, false)
    if ethernet then
      let router ← nd.Nd.default_router mem before.nd
      if router != before.nd.router_told then
        discovery.Link.owe_parameters mem { popped with medium := medium }
      else ok { popped with medium := medium }
    else ok { popped with medium := medium }
  else ok popped

theorem retryAfterPop_ethernet {before popped : Link M A N O N6 R6 D6 Ow OU}
    (media : before.medium = .Ethernet) (kept : popped.medium = before.medium) :
    retryAfterPop mem before popped =
      (if before.owed_up_len = before.upward_notices then
        do
          let router ← nd.Nd.default_router mem before.nd
          if router != before.nd.router_told then discovery.Link.owe_parameters mem popped
          else ok popped
        else ok popped) := by
  have same : { popped with medium := Medium.Ethernet } = popped := by
    rw [← media, ← kept]
  simp [retryAfterPop, media, same]

theorem retryAfterPop_bare {before popped : Link M A N O N6 R6 D6 Ow OU}
    (media : before.medium = .Ip) (kept : popped.medium = before.medium) :
    retryAfterPop mem before popped = ok popped := by
  have same : { popped with medium := Medium.Ip } = popped := by
    rw [← media, ← kept]
  simp [retryAfterPop, media, same]

/-- A retry touches only the last reported router and the upward queue. -/
theorem retryAfterPop_fields {before popped out : Link M A N O N6 R6 D6 Ow OU}
    (kept : popped.medium = before.medium) (run : retryAfterPop mem before popped = ok out) :
    out = { popped with
      nd := { popped.nd with router_told := out.nd.router_told },
      owed_up := out.owed_up, owed_up_len := out.owed_up_len } := by
  cases media : before.medium with
  | Ip =>
    rw [retryAfterPop_bare mem media kept, ok.injEq] at run
    subst out
    rfl
  | Ethernet =>
    rw [retryAfterPop_ethernet mem media kept] at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · exact owe_parameters_frame mem run
      · rw [ok.injEq] at run
        subst out
        rfl
    · rw [ok.injEq] at run
      subst out
      rfl

end LinkEffect
