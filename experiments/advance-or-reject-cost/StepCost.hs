{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TypeApplications #-}
-- Full laziness would compute a count once and share it between the runs, so
-- every run after the first would measure nothing.
{-# OPTIONS_GHC -fno-full-laziness #-}

{- | Times how long 'decimalFold', 'clockFold' or 'realFloatFold' takes to
step over many short texts, or over one long one. The texts are built and
forced first, and no filling is looked at, so what is measured is the folds'
steps alone.

Usage: @StepCost (decimal | clock | float) (short | long) <size> <runs>@. The
size is how many short texts there are, or how many characters the long one
has. For each run it prints the fold, the shape, the size, the time in
seconds and the bytes allocated.
-}
module Main (main) where

{- FOURMOLU_DISABLE -}
import Control.Exception  (evaluate)
import Control.Monad      (replicateM_)
import Data.HoleyExp.Text (FillingFold (..),
                           clockFold,
                           decimalFold,
                           fillingStopped,
                           realFloatFold)
import Data.Text          (Text)
import Data.Text          qualified as DT
import GHC.Clock          (getMonotonicTime)
import System.Environment (getArgs)
import System.Exit        (die)
import System.Mem         (getAllocationCounter,
                           performGC)
import Text.Printf        (printf)
import Text.Read          (readMaybe)
{- FOURMOLU_ENABLE -}

-- | How many of the texts stop the fold, each read whole. It isn't inlined,
-- so that no run shares its work with another. @filling@ is the type of the
-- fold's fillings.
stoppedCount :: FillingFold filling -> [Text] -> Int
stoppedCount holeFold = foldl' countStopped 0
  where
    -- The count, with one more text read.
    countStopped :: Int -> Text -> Int
    countStopped count text
        | fillingStopped (foldMore holeFold text) = count + 1
        | otherwise = count
{-# NOINLINE stoppedCount #-}

-- | The count of a fold by its name on the command line.
countNamed :: String -> Maybe ([Text] -> Int)
countNamed "decimal" = Just (stoppedCount decimalFold)
countNamed "clock" = Just (stoppedCount clockFold)
countNamed "float" = Just (stoppedCount (realFloatFold @Double))
countNamed _ = Nothing

-- | A short text the named fold reads whole, a different one for each number.
shortText :: String -> Int -> Text
shortText "clock" number = DT.show number <> ":30:59"
shortText "float" number = "-" <> DT.show number <> ".25e-3"
shortText _ number = "-" <> DT.show number <> ".12345"

-- | The texts of a shape by its name on the command line, for the named fold
-- and a size. The long text is all zeros, so that the digits' value stays
-- small, and its arithmetic costs the same for each.
textsNamed :: String -> String -> Int -> Maybe [Text]
textsNamed foldName "short" size =
    Just (map (shortText foldName) [100000 .. 99999 + size])
textsNamed _ "long" size = Just [DT.replicate size "0"]
textsNamed _ _ _ = Nothing

-- | Reads the arguments, builds and forces the texts, then times each run.
main :: IO ()
main = do
    arguments <- getArgs
    case arguments of
        [foldName, shapeName, sizeText, runsText]
            | Just countStops <- countNamed foldName
            , Just size <- readMaybe sizeText
            , Just runs <- readMaybe runsText
            , Just texts <- textsNamed foldName shapeName size -> do
                _ <- evaluate (sum (map DT.length texts))
                replicateM_ runs $ do
                    performGC
                    -- The counter counts down as the thread allocates.
                    counterBefore <- getAllocationCounter
                    timeBefore <- getMonotonicTime
                    stopped <- evaluate (countStops texts)
                    timeAfter <- getMonotonicTime
                    counterAfter <- getAllocationCounter
                    if stopped == 0
                        then
                            printf
                                "%s %s %d %.4f s %s bytes\n"
                                foldName
                                shapeName
                                size
                                (timeAfter - timeBefore)
                                (show (counterBefore - counterAfter))
                        else die "a text stopped its fold"
        _ -> die "usage: StepCost (decimal|clock|float) (short|long) size runs"
