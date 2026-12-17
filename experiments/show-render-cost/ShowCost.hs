{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE OverloadedStrings #-}

{- | Times 'show' or 'render' on an expression of many plugged holes, laid
out as one run or as many runs of one hole each. The expression is built
and forced first, so the time printed is that of the output alone.

Usage: @ShowCost (show | render) (one-run | many-runs) <number of holes>@.
It prints the output, the shape, the number of holes, the length of the
output and the time in seconds.
-}
module Main (main) where

{- FOURMOLU_DISABLE -}
import Control.Exception  (evaluate)
import Data.HoleyExp.Text (FilledAs (..),
                           HExp,
                           plugged,
                           render)
import Data.Text          (Text)
import Data.Text          qualified as DT
import GHC.Clock          (getMonotonicTime)
import System.Environment (getArgs)
import System.Exit        (die)
import Text.Printf        (printf)
import Text.Read          (readMaybe)
{- FOURMOLU_ENABLE -}

-- | The output measured.
data Output
    = -- | The @$i(f)@ syntax, as 'show' writes it.
      ShowOutput
    | -- | The text, as 'render' gives it.
      RenderOutput

-- | How the holes are laid out.
data Shape
    = -- | One run of holes, between two chunks.
      OneRun
    | -- | A run of one hole after each chunk.
      ManyRuns

-- | An output by its name on the command line.
outputNamed :: String -> Maybe Output
outputNamed "show" = Just ShowOutput
outputNamed "render" = Just RenderOutput
outputNamed _ = Nothing

-- | A shape by its name on the command line.
shapeNamed :: String -> Maybe Shape
shapeNamed "one-run" = Just OneRun
shapeNamed "many-runs" = Just ManyRuns
shapeNamed _ = Nothing

-- | A hole plugged with @x@.
pluggedX :: Word -> HExp Text Text
pluggedX holeIndex = plugged holeIndex "x"

-- | An expression of the given shape, with the given number of holes.
expressionOf :: Shape -> Word -> HExp Text Text
expressionOf OneRun holeCount =
    "a" <> mconcat (map pluggedX [1 .. holeCount]) <> "b"
expressionOf ManyRuns holeCount =
    mconcat (map (\holeIndex -> "c" <> pluggedX holeIndex) [1 .. holeCount])

-- | Forces the output of an expression, and gives its length.
outputLength :: Output -> HExp Text Text -> IO Int
outputLength ShowOutput expression = evaluate (length (show expression))
outputLength RenderOutput expression =
    maybe
        (die "render gave no text")
        (evaluate . DT.length)
        (render FilledAsHole expression)

-- | Reads the arguments, builds and forces the expression, then times its
-- output.
main :: IO ()
main = do
    arguments <- getArgs
    case arguments of
        [outputName, shapeName, sizeText] -> do
            output <-
                maybe (die ("unknown output: " <> outputName)) pure $
                    outputNamed outputName
            shape <-
                maybe (die ("unknown shape: " <> shapeName)) pure $
                    shapeNamed shapeName
            holeCount <-
                maybe (die ("not a number of holes: " <> sizeText)) pure $
                    readMaybe sizeText
            let expression :: HExp Text Text
                expression = expressionOf shape holeCount
            -- Comparing an expression with itself walks its whole
            -- structure and props, so the build is done before timing.
            _ <- evaluate (expression == expression)
            startTime <- getMonotonicTime
            lengthOfOutput <- outputLength output expression
            endTime <- getMonotonicTime
            printf
                "%s %s %d holes: %d characters, %.3f s\n"
                outputName
                shapeName
                holeCount
                lengthOfOutput
                (endTime - startTime)
        _ ->
            die
                "usage: ShowCost (show | render) (one-run | many-runs) \
                \<number of holes>"
