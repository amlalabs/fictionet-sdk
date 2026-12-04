import Step.Base

/-! A step file importing another step file: this file must fail to build. -/

theorem next_step : True := base_step
-- error: fragile proof (step import): this Step/ file imports the Step/ module Step.Base; move the lemma it needs to a lemma file
